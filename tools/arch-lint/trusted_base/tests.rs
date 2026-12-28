// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 over hand-written fixture workspaces, and over this repository.

use std::{fs, path::Path};

use ix_trace_rs::trace;
use tempfile::TempDir;

use super::{
    check, data, index::Index, spec, BaseRow, Check, Classes, Entry, ExceptionRow, Extent, Named,
    NamedFrom, Outcome, Policy, Rule, Subject,
};

mod route_rules;

#[test]
#[trace("FR-1051-AC-4", "FR-1051-AC-23", "FR-1051-AC-41")]
fn retained_premise_findings_match_only_the_exact_entry_and_path() {
    const ORIGINAL: &str = "fsl_replay::planner::transfer::settle_transfer";
    const OTHER: &str = "fsl_replay::planner::transfer::settle_other";
    const ROWS: &[ExceptionRow] = &[ExceptionRow {
        id: "O-10",
        rule: Rule::ProducerObject,
        concerns: &[(
            "planner/transfer.rs",
            &["fsl-replay/src/planner/transfer.rs"],
        )],
        planned: false,
    }];
    const KNOWN: &[Entry] = &[Entry {
        row: "O-10",
        rule: Rule::ProducerObject,
        item: ORIGINAL,
        takes: "GraphReplayResult through premises.replay",
    }];
    const STALE: &[Entry] = &[Entry {
        row: "O-10",
        rule: Rule::ProducerObject,
        item: ORIGINAL,
        takes: "GraphReplayResult through premises.removed",
    }];
    let fixture = Fixture::new();
    fixture.write("fsl-replay/src/lib.rs", "pub mod planner;")
        .write("fsl-replay/src/planner.rs", "pub mod transfer;")
        .write("fsl-replay/src/planner/transfer.rs", "pub struct GraphReplayResult; pub struct Earlier { pub replay: GraphReplayResult } pub fn settle_transfer(premises: Earlier, new_path: GraphReplayResult) {} pub fn settle_other(premises: Earlier) {}");
    let policy = Policy {
        settlement_entries: &[ORIGINAL, OTHER],
        exceptions: ROWS,
        entries: KNOWN,
        ..BARE
    };
    let outcome = fixture.run(&policy);
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.recorded, 1);
    assert_eq!(outcome.findings, [
        format!("check entry {ORIGINAL} takes producer-built GraphReplayResult through new_path"),
        format!("check entry {OTHER} takes producer-built GraphReplayResult through premises.replay"),
    ]);
    let stale = fixture.run(&Policy {
        entries: STALE,
        ..policy
    });
    assert!(
        stale
            .errors
            .iter()
            .any(|error| error.contains("stale entry") && error.contains("premises.removed")),
        "{}",
        stale.report()
    );
    assert!(
        stale
            .findings
            .iter()
            .any(|finding| finding.contains(ORIGINAL) && finding.contains("premises.replay")),
        "{}",
        stale.report()
    );
}

#[test]
#[trace("FR-1051-AC-9")]
fn retained_premise_path_changes_are_named_by_spec_consistency() {
    let requirement = read(REQUIREMENT);
    assert!(!data::FSL.entries.iter().any(|entry| entry.row == "O-10"));
    assert!(!data::FSL.exceptions.iter().any(|row| row.id == "O-10"));
    const SYNTHETIC: &[Entry] = &[Entry {
        row: "O-10",
        rule: Rule::ProducerObject,
        item: "fsl_replay_planner::planner::transfer::settle_transfer",
        takes: "GraphReplayResult through premises.0.Native.1.replay.ModelGraph.0",
    }];
    let differences = spec::differences(&requirement, &Policy {
        entries: SYNTHETIC,
        ..data::FSL
    });
    assert!(has(&differences, "O-10 retained premise paths: the data has fsl_replay_planner::planner::transfer::settle_transfer GraphReplayResult through premises.0.Native.1.replay.ModelGraph.0, FR-1051 does not"), "{differences:#?}");
}

#[test]
#[trace("FR-1051-AC-1", "FR-1051-AC-2", "FR-1051-AC-8")]
fn task_native_accessors_do_not_readmit_producer_behavior() {
    const GETTER: &str = "fsl_eval::simulation::model::task_automaton::Guard::alternatives";
    assert!(data::FSL.codec.contains(&(GETTER, "C-3")));
    assert!(!data::FSL.exceptions.iter().any(|row| row.id == "S-8"));
    assert!(!data::FSL.entries.iter().any(|entry| entry.row == "S-8"));
    for retain_b6 in [true, false] {
        let fixture = Fixture::new();
        fixture.write("fsl-eval/src/lib.rs", "pub mod simulation { pub mod model { pub mod task_automaton; pub mod task_key; pub mod task_product; } }");
        fixture.write("fsl-eval/src/simulation/model/task_automaton.rs", "pub struct Guard { pub alternatives: Vec<bool> } impl Guard { pub fn alternatives(&self) -> &[bool] { &self.alternatives } pub fn holds(&self) -> bool { self.alternatives.iter().any(|value| *value) } } pub struct TaskAutomaton; impl TaskAutomaton { pub fn new() -> Self { Self } }");
        fixture.write(
            "fsl-eval/src/simulation/model/task_key.rs",
            "pub fn write_task_control() {}\n",
        );
        fixture.write("fsl-eval/src/simulation/model/task_product.rs", "pub struct TaskProductSystem; impl TaskProductSystem { pub fn new() -> Self { Self } }\n");
        let mut base: Vec<BaseRow> = BARE
            .base
            .iter()
            .filter(|row| row.id != "B-5")
            .copied()
            .collect();
        base.extend(
            data::FSL
                .base
                .iter()
                .filter(|row| row.id == "B-5" || (retain_b6 && row.id == "B-6"))
                .copied(),
        );
        base.push(BaseRow {
            id: "B-12",
            modules: &[],
            prefix: "",
            extent: Extent::Recorded,
            except: &[],
            recorded: &[],
            type_items: &["fsl_eval::simulation::model::task_automaton::Guard"],
        });
        let policy = Policy {
            base: Box::leak(base.into_boxed_slice()),
            codec: &[(GETTER, "C-3")],
            ..BARE
        };
        fixture.checker("use fsl_eval::simulation::model::task_automaton::Guard; pub fn read(value: &Guard) { Guard::alternatives(value); }\n");
        fixture.analyze("use fsl_eval::simulation::model::task_automaton::Guard; pub fn read(value: &Guard) { Guard::alternatives(value); Guard::holds(value); }\n");
        let positive = fixture.run(&policy);
        assert!(positive.passed(), "{}", positive.report());
        fixture.checker("use fsl_eval::simulation::model::task_automaton::{Guard, TaskAutomaton}; pub fn read(value: &Guard) { Guard::alternatives(value); Guard::holds(value); TaskAutomaton::new(); fsl_eval::simulation::model::task_key::write_task_control(); fsl_eval::simulation::model::task_product::TaskProductSystem::new(); }\n");
        let negative = fixture.run(&policy);
        assert!(negative.errors.is_empty(), "{}", negative.report());
        for item in [
            "Guard::holds",
            "TaskAutomaton::new",
            "task_key::write_task_control",
            "TaskProductSystem::new",
        ] {
            assert!(
                negative
                    .findings
                    .iter()
                    .any(|finding| finding.contains(item)),
                "{item}, B6={retain_b6}: {}",
                negative.report()
            );
        }
        assert!(
            negative.findings.iter().any(|finding| finding
                .contains("is shared outside the trusted base")
                && finding.contains("Guard::holds")),
            "{}",
            negative.report()
        );
        let missing = fixture.run(&Policy {
            codec: &[
                (GETTER, "C-3"),
                (
                    "fsl_eval::simulation::model::task_automaton::Guard::missing",
                    "C-3",
                ),
            ],
            ..policy
        });
        assert!(
            missing
                .errors
                .iter()
                .any(|error| error.contains("Guard::missing") && error.contains("does not exist")),
            "{}",
            missing.report()
        );
    }
}

#[test]
#[trace("FR-1051-AC-9")]
fn task_producer_file_exclusions_are_checked_against_the_spec() {
    let requirement = read(REQUIREMENT);
    for file in ["task_automaton.rs", "task_key.rs", "task_product.rs"] {
        let path = format!("fsl-eval/src/simulation/model/{file}");
        let changed = requirement.replace(
            &format!("`{path}`"),
            "`fsl-eval/src/simulation/model/other.rs`",
        );
        let differences = spec::differences(&changed, &data::FSL);
        for row in ["B-5", "B-6"] {
            assert!(
                has(
                    &differences,
                    &format!(
                        "base row {row} producer files: the data has {path}, FR-1051 does not"
                    )
                ),
                "{differences:#?}"
            );
        }
    }
}

#[test]
#[trace("FR-1051-AC-4", "FR-1051-AC-8", "FR-1030-AC-13")]
fn checked_transfer_settlement_rejects_a_producer_built_parameter() {
    let fixture = Fixture::new();
    fixture
        .write("fsl-replay/src/lib.rs", "pub mod planner;\n")
        .write("fsl-replay/src/planner.rs", "pub mod transfer;\n")
        .write(
            "fsl-replay/src/planner/transfer.rs",
            "pub fn settle_transfer() {}\n",
        );
    let policy = Policy {
        settlement_entries: &["fsl_replay::planner::transfer::settle_transfer"],
        ..BARE
    };
    assert!(
        fixture.run(&policy).passed(),
        "the checked-input boundary is settling code"
    );
    fixture.write(
        "fsl-replay/src/planner/transfer.rs",
        "pub fn settle_transfer(system: &fsl_eval::simulation::model::ModelSystem) {}\n",
    );
    let outcome = fixture.run(&policy);
    assert_eq!(outcome.findings, ["check entry fsl_replay::planner::transfer::settle_transfer takes producer-built ModelSystem through system"]);
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    for source in ["pub fn removed_entry() {}\n", "fn settle_transfer() {}\n"] {
        fixture.write("fsl-replay/src/planner/transfer.rs", source);
        assert!(fixture.run(&policy).errors.iter().any(|error| error.contains(
            "settlement entry fsl_replay::planner::transfer::settle_transfer: not a public function of settling code"
        )));
    }
}

#[trace("FR-1051-AC-41", "FR-1051-AC-42")]
#[test]
fn settlement_inputs_reject_replay_decisions_through_errors_aliases_and_traits() {
    let fixture = Fixture::new();
    fixture
        .write("fsl-replay/src/lib.rs", "pub mod planner;\n")
        .write("fsl-replay/src/planner.rs", "pub mod transfer;\n");
    let policy = Policy {
        settlement_entries: &["fsl_replay::planner::transfer::settle_transfer"],
        ..BARE
    };
    for decision in data::FSL.replay_decision_types {
        for carried in [
            format!("pub fn settle_transfer(value: {decision}) {{}}"),
            format!("type Alias = {decision}; pub fn settle_transfer(value: Vec<Option<Alias>>) {{}}"),
            format!("pub enum NativeError {{ ConsumingUse {{ original: Option<Box<{decision}>> }} }} pub fn settle_transfer(value: Result<(), NativeError>) {{}}"),
            format!("pub trait Carry {{ type Evidence; }} pub fn settle_transfer<T: Carry<Evidence = {decision}>>(value: T) {{}}"),
        ] {
            fixture.write("fsl-replay/src/planner/transfer.rs", &format!("pub struct {decision}; {carried}\n"));
            let outcome = fixture.run(&policy);
            assert!(outcome.errors.is_empty(), "{}", outcome.report());
            assert!(outcome.findings.iter().any(|finding| finding.contains(decision)), "{decision}: {}", outcome.report());
        }
    }
    for carried in [
        "pub struct NativeError { pub callback: fn() } pub fn settle_transfer(value: Result<(), NativeError>) {}",
        "pub enum ReplayRefusal { ConsumingUse { callback: fn() } } pub fn settle_transfer(value: Result<(), ReplayRefusal>) {}",
        "pub struct HarmlessName { pub callback: Box<dyn Fn()> } pub fn settle_transfer(value: HarmlessName) {}",
    ] {
        fixture.write("fsl-replay/src/planner/transfer.rs", carried);
        let outcome = fixture.run(&policy);
        assert!(!outcome.findings.is_empty(), "{}", outcome.report());
    }
    fixture.write("fsl-replay/src/planner/transfer.rs", "pub struct ReplayRequest { pub model: String, pub indices: Vec<usize> } pub fn settle_transfer(value: ReplayRequest) {}\n");
    assert!(
        fixture.run(&policy).passed(),
        "concrete request data is admitted"
    );
}

#[trace("FR-1051-AC-8", "FR-1051-AC-39")]
#[test]
fn actual_settlement_inventory_keeps_all_required_decision_functions() {
    for required in [
        "fsl_replay_settle::model_check::hyper_settle::settle_hyper_check_with",
        "fsl_replay_settle::settle::contract_check::settle_contract_outcome",
        "fsl_replay_settle::model_check::existential_settle::settle_closed",
        "fsl_replay_settle::settle::protocol_analysis::settle_protocol_projection",
        "fsl_replay_settle::settle::protocol_analysis::settle_protocol_realizability",
        "fsl_replay_settle::settle::protocol_analysis::settle_recording_native",
    ] {
        assert!(
            data::FSL.settlement_decisions.contains(&required),
            "required settlement decision is not inspected: {required}"
        );
        assert!(
            !data::FSL.settlement_entries.contains(&required),
            "private native decisions are not public checked-input entries: {required}"
        );
    }
}

#[trace("FR-1051-AC-39")]
#[test]
fn settlement_inventory_lists_entries_and_refuses_missing_or_wrong_class() {
    const ENTRY: &str = "fsl_replay::settle::closed";
    let policy = Policy {
        settlement_decisions: &[ENTRY],
        ..BARE
    };
    let fixture = Fixture::new();
    fixture.write("fsl-replay/src/lib.rs", "pub mod settle;");
    fixture.write("fsl-replay/src/settle.rs", "pub fn closed() {}");
    let outcome = fixture.run(&policy);
    assert!(outcome.passed(), "{}", outcome.report());
    assert!(outcome
        .report()
        .contains(&format!("settlement entry {ENTRY}")));

    fixture.write("fsl-replay/src/settle.rs", "fn closed() {}");
    let private = fixture.run(&policy);
    assert!(private.passed(), "{}", private.report());

    fixture.write("fsl-replay/src/settle.rs", "pub fn another() {}");
    let missing = fixture.run(&policy);
    assert!(
        missing.errors.iter().any(|error| error.contains(ENTRY)),
        "{}",
        missing.report()
    );

    let wrong = Policy {
        settlement_decisions: &["fsl_replay::certificate::closed"],
        ..BARE
    };
    fixture.checker("pub fn closed() {}");
    let outcome = fixture.run(&wrong);
    assert!(
        outcome
            .errors
            .iter()
            .any(|error| error.contains("must name one settling function")),
        "{}",
        outcome.report()
    );
}

/// The base rows the fixtures use, with nothing recorded.
const BASE: &[BaseRow] = &[
    BaseRow {
        id: "B-2",
        modules: &["std", "fsl_route"],
        prefix: "",
        extent: Extent::WholeCrate,
        except: &[],
        recorded: &[],
        type_items: &[],
    },
    BaseRow {
        id: "B-4",
        modules: &["filament_exact"],
        prefix: "",
        extent: Extent::WholeCrate,
        except: &[],
        recorded: &[],
        type_items: &[],
    },
    BaseRow {
        id: "B-5",
        modules: &["fsl_eval::simulation"],
        prefix: "",
        extent: Extent::Module,
        except: &[],
        recorded: &[],
        type_items: &[],
    },
];

/// The real classes and producer-built types over empty lists.
const BARE: Policy = Policy {
    classes: data::FSL.classes,
    base: BASE,
    exceptions: &[],
    routes: &[],
    producer_types: data::FSL.producer_types,
    check_entries: &[],
    settlement_entries: &[],
    replay_decision_types: data::FSL.replay_decision_types,
    codec: &[],
    codec_classes: data::FSL.codec_classes,
    entries: &[],
    subjects: &[],
    named_from: &[],
    route_rules: &[],
    settlement_decisions: &[],
};

const EVAL: &str = "pub mod simulation {
    pub struct StateKey;
    pub mod model {
        pub struct ModelSystem;
        pub trait ModelLetters {}
        pub struct ScheduleSubject;
    }
}
pub mod probabilistic {
    pub struct MeasurePlan;
    impl MeasurePlan {
        pub fn derive() -> u32 { 0 }
    }
    pub fn step() {}
}
pub mod value {
    pub fn model_value() {}
}
";

struct Fixture(TempDir);

impl Fixture {
    /// A workspace of `fsl-eval`, `fsl-replay` and `fsl-analyze`.
    fn new() -> Self {
        let fixture = Self(tempfile::tempdir().unwrap());
        fixture.write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-foundation\", \"fsl-eval\", \"fsl-replay\", \"fsl-analyze\"]\nresolver = \"2\"\n",
        );
        fixture.package("fsl-foundation", "");
        fixture.package(
            "fsl-eval",
            "fsl-foundation = { path = \"../fsl-foundation\" }\n",
        );
        fixture.package(
            "fsl-replay",
            "fsl-eval = { path = \"../fsl-eval\" }\nfsl-foundation = { path = \"../fsl-foundation\" }\nfilament-exact = \"1\"\n",
        );
        fixture.package(
            "fsl-analyze",
            "fsl-eval = { path = \"../fsl-eval\" }\nfsl-replay = { path = \"../fsl-replay\" }\nfsl-foundation = { path = \"../fsl-foundation\" }\n",
        );
        fixture.write("fsl-foundation/src/lib.rs", "pub mod task_transition { pub struct TaskTransitionIdentity; pub enum TaskTransitionAction { Activate } pub enum TaskProductTransition { TerminalStutter } }");
        fixture.write("fsl-eval/src/lib.rs", EVAL);
        fixture.write("fsl-replay/src/lib.rs", "");
        fixture.write("fsl-analyze/src/lib.rs", "");
        fixture
    }

    fn write(&self, relative: &str, contents: &str) -> &Self {
        let path = self.0.path().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
        self
    }

    fn package(&self, name: &str, dependencies: &str) {
        self.write(
            &format!("{name}/Cargo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\
                 [dependencies]\n{dependencies}"
            ),
        );
    }

    /// `fsl-replay` with `certificate.rs`, a checker file, holding `source`.
    fn checker(&self, source: &str) -> &Self {
        self.write("fsl-replay/src/lib.rs", "pub mod certificate;\n")
            .write("fsl-replay/src/certificate.rs", source)
    }

    /// A facade checker reading a module owned by the replay base.
    fn replay_base(&self, module: &str, contents: &str) {
        self.write(
            "Cargo.toml",
            r#"[workspace]
members = ["fsl-foundation", "fsl-eval", "fsl-replay", "fsl-replay-base", "fsl-analyze"]
resolver = "2"
"#,
        );
        self.package("fsl-replay-base", "");
        self.package(
            "fsl-replay",
            "fsl-replay-base = { path = \"../fsl-replay-base\" }\n",
        );
        self.write(
            "fsl-replay-base/src/lib.rs",
            &format!("pub mod {module};\n"),
        )
        .write(&format!("fsl-replay-base/src/{module}.rs"), contents);
    }

    fn analyze(&self, source: &str) -> &Self {
        self.write("fsl-analyze/src/lib.rs", source)
    }

    /// A moved fairness kernel with only the existing `fsl-eval` facade
    /// available to replay.
    fn fairness_kernel(&self) -> &Self {
        self.write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-eval\", \"fsl-eval-kernel\", \"fsl-replay\", \"fsl-analyze\"]\nresolver = \"2\"\n",
        );
        self.package("fsl-eval-kernel", "");
        self.package(
            "fsl-eval",
            "fsl-eval-kernel = { path = \"../fsl-eval-kernel\" }\n",
        );
        self.write(
            "fsl-eval-kernel/src/lib.rs",
            "pub mod fairness {
pub mod constraint { pub struct Constraint; impl Constraint { pub fn is_taken_by() {} } }
pub mod graph {
    pub struct Identity(u64); impl Identity { pub const fn new(value: u64) -> Self { Self(value) } }
    pub struct Vertex(usize); impl Vertex { pub const fn new(index: usize) -> Self { Self(index) } }
    pub struct Graph; impl Graph { pub fn new() {} }
    pub enum EdgeLabel { Stutter }
}
pub mod lasso {
    use super::graph::{Identity, EdgeLabel};
    pub struct LoopStep { pub enabled: std::collections::BTreeSet<Identity>, pub label: EdgeLabel }
    impl LoopStep { pub fn new(enabled: impl IntoIterator<Item = Identity>, label: EdgeLabel) -> Self {
        Self { enabled: enabled.into_iter().collect(), label }
    } }
    pub fn check_loop() {}
}
pub mod refine { pub fn analyze() {} }
pub mod scc { pub fn components() {} pub fn is_live() {} }
pub use constraint::Constraint;
pub use graph::{EdgeLabel, Graph, Identity, Vertex};
pub use lasso::{check_loop, LoopStep};
pub use refine::analyze;
pub use scc::{components, is_live};
}",
        );
        self.write(
            "fsl-eval/src/lib.rs",
            "pub mod fairness {
pub use fsl_eval_kernel::fairness::{analyze, check_loop, components, is_live, Constraint, EdgeLabel, Graph, Identity, LoopStep, Vertex};
}",
        );
        self
    }

    /// A moved probabilistic kernel exposed through the existing evaluator facade.
    fn probabilistic_kernel(&self) -> &Self {
        self.write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"fsl-eval\", \"fsl-eval-kernel\", \"fsl-replay\", \"fsl-analyze\"]\nresolver = \"2\"\n",
        );
        self.package("fsl-eval-kernel", "");
        self.package(
            "fsl-eval",
            "fsl-eval-kernel = { path = \"../fsl-eval-kernel\" }\n",
        );
        self.write(
            "fsl-eval-kernel/src/lib.rs",
            "pub mod probabilistic { pub struct MeasurePlan; pub struct MonitorState; pub fn advance() {} }\n",
        );
        self.write(
            "fsl-eval/src/lib.rs",
            "pub mod probabilistic { pub use fsl_eval_kernel::probabilistic::*; }\n",
        );
        self.package(
            "fsl-replay",
            "fsl-eval = { path = \"../fsl-eval\" }\nfsl-eval-kernel = { path = \"../fsl-eval-kernel\" }\n",
        );
        self
    }

    fn run(&self, policy: &Policy) -> Outcome {
        check(self.0.path(), policy).unwrap()
    }
}

fn has(lines: &[String], expected: &str) -> bool {
    lines.iter().any(|line| line == expected)
}

#[trace("FR-1051-AC-1")]
#[test]
fn checker_code_naming_outside_the_base_fails_with_its_site() {
    let fixture = Fixture::new();
    fixture.checker(
        "use fsl_analyze::run;
use fsl_eval::probabilistic::MeasurePlan;
",
    );
    fixture.analyze("pub fn run() {}\n");
    fixture.package(
        "fsl-replay",
        "fsl-eval = { path = \"../fsl-eval\" }\nfsl-analyze = \"1\"\n",
    );
    let outcome = fixture.run(&BARE);
    assert!(!outcome.passed());
    assert_eq!(
        outcome.findings,
        [
            "checker code names fsl_analyze::run outside the trusted base: \
             fsl-replay/src/certificate.rs:1",
            "checker code names fsl_eval::probabilistic::MeasurePlan outside the trusted base: \
             fsl-replay/src/certificate.rs:2",
        ]
    );
}

#[trace("FR-1051-AC-1")]
#[test]
fn checker_code_cannot_name_the_encoding_kernel() {
    let fixture = Fixture::new();
    fixture.checker("use fsl_eval_kernel::Enc;\n");
    fixture.package(
        "fsl-replay",
        "fsl-eval = { path = \"../fsl-eval\" }\nfsl-eval-kernel = \"1\"\nfilament-exact = \"1\"\n",
    );
    let outcome = fixture.run(&BARE);
    assert!(!outcome.passed());
    assert_eq!(
        outcome.findings,
        ["checker code names fsl_eval_kernel::Enc outside the trusted base: fsl-replay/src/certificate.rs:1"]
    );
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn moved_kernel_state_key_is_admitted_without_admitting_other_kernel_items() {
    const B14: BaseRow = BaseRow {
        id: "B-14",
        modules: &["fsl_eval_kernel"],
        prefix: "",
        extent: Extent::Recorded,
        except: &[],
        recorded: &[],
        type_items: &["fsl_eval_kernel::StateKey"],
    };
    const BASE_WITH_B14: &[BaseRow] = &[BASE[0], BASE[1], BASE[2], B14];
    let spec_differences = spec::differences(&read(REQUIREMENT), &data::FSL);
    assert!(
        spec_differences
            .iter()
            .all(|difference| !difference.contains("B-14")),
        "{spec_differences:#?}"
    );
    let fixture = Fixture::new();
    fixture.write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"fsl-eval-kernel\", \"fsl-eval\", \"fsl-replay\", \"fsl-analyze\"]\nresolver = \"2\"\n",
    );
    fixture.package("fsl-eval-kernel", "");
    fixture.write(
        "fsl-eval-kernel/src/lib.rs",
        "pub struct StateKey; pub struct Enc;\n",
    );
    fixture.package(
        "fsl-eval",
        "fsl-eval-kernel = { path = \"../fsl-eval-kernel\" }\n",
    );
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod simulation { pub use fsl_eval_kernel::StateKey; }\n",
    );
    fixture.package(
        "fsl-replay",
        "fsl-eval = { path = \"../fsl-eval\" }\nfsl-eval-kernel = { path = \"../fsl-eval-kernel\" }\nfilament-exact = \"1\"\n",
    );
    fixture.checker(
        "use fsl_eval::simulation::StateKey;\nuse fsl_eval_kernel::Enc;\npub fn f(_: (StateKey, Enc)) {}\n",
    );
    let outcome = fixture.run(&Policy {
        base: BASE_WITH_B14,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert!(!outcome.findings.is_empty(), "{}", outcome.report());
    assert!(
        outcome
            .findings
            .iter()
            .all(|finding| finding.contains("fsl_eval_kernel::Enc")),
        "{:#?}",
        outcome.findings
    );
}

#[trace("FR-1051-AC-1")]
#[test]
fn checker_code_naming_only_the_base_passes() {
    let fixture = Fixture::new();
    fixture.checker(
        "use std::collections::BTreeMap;
use filament_exact::Integer;
use fsl_eval::simulation::{model::ModelSystem, StateKey};
pub fn f(_: BTreeMap<StateKey, Integer>) -> Option<ModelSystem> { None }
",
    );
    let outcome = fixture.run(&BARE);
    assert!(outcome.passed(), "{}", outcome.report());
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn supplied_schedule_codec_does_not_admit_source_or_action_derivation() {
    const CODEC: &str = "fsl_replay_base::product_action::Schedule::read_canonical";
    const BUDGETED: &str = "fsl_replay_base::product_action::Schedule::read_canonical_with_budget";
    const ACTION_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &["product_action"],
        prefix: "fsl_replay_base::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[],
    }];
    assert!(data::FSL.codec.contains(&(CODEC, "C-1")));
    assert!(data::FSL.codec.contains(&(BUDGETED, "C-1")));
    let fixture = Fixture::new();
    fixture.replay_base("product_action", "pub struct Schedule; impl Schedule { pub fn read_canonical() {} pub fn read_canonical_with_budget() {} pub fn of() {} } pub struct ProductAction; impl ProductAction { pub fn parse() {} }");
    fixture.checker("use fsl_replay_base::product_action::{Schedule,ProductAction}; fn read() { Schedule::read_canonical(); Schedule::read_canonical_with_budget(); Schedule::of(); ProductAction::parse(); }");
    let outcome = fixture.run(&Policy {
        base: ACTION_DATA,
        codec: &[(CODEC, "C-1"), (BUDGETED, "C-1")],
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings.len(), 2, "{}", outcome.report());
    assert!(
        outcome
            .findings
            .iter()
            .any(|finding| finding.contains("Schedule::of")),
        "{}",
        outcome.report()
    );
    assert!(
        outcome
            .findings
            .iter()
            .any(|finding| finding.contains("ProductAction::parse")),
        "{}",
        outcome.report()
    );
    assert!(
        !outcome
            .findings
            .iter()
            .any(|finding| finding.contains("Schedule::read_canonical")),
        "{}",
        outcome.report()
    );
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn supplied_model_selectors_do_not_admit_occurrence_or_target_derivation() {
    const TYPES: &[&str] = &[
        "fsl_replay_base::target::ModelSubjectTarget",
        "fsl_replay_base::target::ReplayTarget",
    ];
    const ROOT: &str = "fsl_replay_base::target::ModelSubjectTarget::model_root";
    const TARGET_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay_base::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: TYPES,
    }];
    for item in TYPES {
        assert!(data::FSL
            .base
            .iter()
            .any(|row| row.type_items.contains(item)));
    }
    assert!(data::FSL.codec.contains(&(ROOT, "C-3")));
    let fixture = Fixture::new();
    fixture.replay_base("target", "pub struct ModelSubjectTarget; impl ModelSubjectTarget { pub fn model_root() {} pub fn from_occurrence() {} } pub enum ReplayTarget { ModelSubject(ModelSubjectTarget) } impl ReplayTarget { pub fn derive() {} } pub struct TargetMember;");
    fixture.checker("use fsl_replay_base::target::{ModelSubjectTarget,ReplayTarget,TargetMember}; fn read(_:ModelSubjectTarget,_:ReplayTarget,_:TargetMember) { ModelSubjectTarget::model_root(); ModelSubjectTarget::from_occurrence(); ReplayTarget::derive(); }");
    let outcome = fixture.run(&Policy {
        base: TARGET_DATA,
        codec: &[(ROOT, "C-3")],
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings.len(), 3, "{}", outcome.report());
    for item in [
        "ModelSubjectTarget::from_occurrence",
        "ReplayTarget::derive",
        "target::TargetMember",
    ] {
        assert!(
            outcome
                .findings
                .iter()
                .any(|finding| finding.contains(item)),
            "{}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn scoped_projection_error_is_type_data_without_its_projection_behavior() {
    const ITEM: &str = "fsl_replay_base::model_check::subject_identity::settlement_scope::ScopeProjectionError";
    const BEHAVIOR: &str = "fsl_replay_base::model_check::subject_identity::settlement_scope::ScopeProjectionError::project";
    let fixture = Fixture::new();
    fixture.replay_base(
        "model_check/subject_identity/settlement_scope",
        "pub struct ScopeProjectionError; impl ScopeProjectionError { pub fn project() {} }",
    );
    fixture.checker(
        "use fsl_replay_base::model_check::subject_identity::settlement_scope::ScopeProjectionError; fn read(_: ScopeProjectionError) { ScopeProjectionError::project(); }",
    );
    let policy = Policy {
        base: &[BaseRow {
            id: "B-12",
            modules: &["fsl_replay_base::model_check::subject_identity::settlement_scope"],
            prefix: "",
            extent: Extent::TypeItems,
            except: &[],
            recorded: &[],
            type_items: &[ITEM],
        }],
        ..BARE
    };
    let outcome = fixture.run(&policy);
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert!(outcome.findings.iter().any(|finding| finding.contains(BEHAVIOR)));
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn route_setup_is_shared_but_neighboring_execution_behavior_is_not() {
    const ALLOWED: &[&str] = &[
        "fsl_replay_spine::route::STORAGE_SETTINGS",
        "fsl_replay_spine::route::route_bounds",
        "fsl_replay_spine::route::route_ctx",
        "fsl_replay_base::reference_budget::ReferenceResources::new",
        "fsl_eval_kernel::probabilistic::MeasureError::from",
    ];
    const DENIED: &str = "fsl_replay_spine::route::route_exec";
    let fixture = Fixture::new();
    fixture.write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"fsl-replay\", \"fsl-replay-spine\", \"fsl-replay-base\", \"fsl-eval-kernel\"]\nresolver = \"2\"\n",
    );
    fixture.package("fsl-replay-base", "");
    fixture.package("fsl-eval-kernel", "");
    fixture.package(
        "fsl-replay",
        "fsl-replay-spine = { path = \"../fsl-replay-spine\" }\nfsl-replay-base = { path = \"../fsl-replay-base\" }\nfsl-eval-kernel = { path = \"../fsl-eval-kernel\" }\n",
    );
    fixture.package("fsl-replay-spine", "");
    fixture
        .write("fsl-replay-spine/src/lib.rs", "pub mod route;\n")
        .write(
            "fsl-replay-spine/src/route.rs",
            "pub struct StorageSettings; pub const STORAGE_SETTINGS: StorageSettings = StorageSettings; pub fn route_bounds() {} pub fn route_ctx() {} pub fn route_exec() {}\n",
        )
        .write(
            "fsl-replay-base/src/lib.rs",
            "pub mod reference_budget;\n",
        )
        .write(
            "fsl-replay-base/src/reference_budget.rs",
            "pub struct ReferenceResources; impl ReferenceResources { pub fn new() -> Self { Self } }\n",
        )
        .write(
            "fsl-eval-kernel/src/lib.rs",
            "pub mod probabilistic;\n",
        )
        .write(
            "fsl-eval-kernel/src/probabilistic.rs",
            "pub struct MeasureError; impl MeasureError { pub fn from() {} }\n",
        )
        .write(
            "fsl-replay/src/lib.rs",
            "pub fn check() { let _ = fsl_replay_spine::route::STORAGE_SETTINGS; fsl_replay_spine::route::route_bounds(); fsl_replay_spine::route::route_ctx(); let _ = fsl_replay_base::reference_budget::ReferenceResources::new(); let _ = fsl_eval_kernel::probabilistic::MeasureError::from(); fsl_replay_spine::route::route_exec(); }\n",
        );
    let policy = Policy {
        classes: Classes {
            by_file: &[],
            checker_crates: &["fsl-replay"],
            producer_crates: &["fsl-replay-spine"],
            trusted_crates: &["fsl-replay-base", "fsl-eval-kernel"],
            ..BARE.classes
        },
        base: &[
            BaseRow {
                id: "B-17",
                modules: &[
                    "fsl_replay_spine::route",
                    "fsl_replay_base::reference_budget",
                    "fsl_eval_kernel::probabilistic",
                ],
                prefix: "",
                extent: Extent::Recorded,
                except: &[],
                recorded: ALLOWED,
                type_items: &["fsl_replay_base::reference_budget::ReferenceResources"],
            },
            BaseRow {
                id: "B-12",
                modules: &["fsl_eval_kernel::probabilistic"],
                prefix: "",
                extent: Extent::TypeItems,
                except: &[],
                recorded: &[],
                type_items: &[
                    "fsl_eval_kernel::probabilistic::MeasureError",
                ],
            },
        ],
        ..BARE
    };
    let outcome = fixture.run(&policy);
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings.len(), 1, "{}", outcome.report());
    assert!(outcome.findings[0].contains(DENIED), "{}", outcome.report());
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn wire_projections_are_exact_codec_items_not_module_wide_behavior() {
    const ALLOWED: &[&str] = &[
        "fsl_replay_base::shared_wire::diagnostic::stop_record_catalog",
        "fsl_replay_base::shared_wire::diagnostic::stop_catalog",
        "fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog",
        "fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes",
        "fsl_replay_base::shared_wire::rational::whole_rational",
        "fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits::interval_scalar_needed",
    ];
    const DENIED: &str = "fsl_replay_base::shared_wire::diagnostic::decide_verdict";
    let fixture = Fixture::new();
    fixture.write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"fsl-replay\", \"fsl-replay-base\"]\nresolver = \"2\"\n",
    );
    fixture.package("fsl-replay-base", "");
    fixture.package(
        "fsl-replay",
        "fsl-replay-base = { path = \"../fsl-replay-base\" }\n",
    );
    fixture
        .write(
            "fsl-replay-base/src/lib.rs",
            "pub mod shared_wire; pub mod probability_certificate;\n",
        )
        .write(
            "fsl-replay-base/src/shared_wire.rs",
            "pub mod diagnostic { pub fn stop_record_catalog() {} pub fn stop_catalog() {} pub fn kernel_stop_catalog() {} pub fn stop_allocation_bytes() {} pub fn decide_verdict() {} } pub mod rational { pub fn whole_rational() {} }\n",
        )
        .write(
            "fsl-replay-base/src/probability_certificate.rs",
            "pub mod document { pub mod vocabulary { pub struct ProbabilityDocumentLimits; impl ProbabilityDocumentLimits { pub fn interval_scalar_needed() {} } } }\n",
        )
        .write(
            "fsl-replay/src/lib.rs",
            "pub fn check() { use fsl_replay_base::shared_wire::{diagnostic, rational}; diagnostic::stop_record_catalog(); diagnostic::stop_catalog(); diagnostic::kernel_stop_catalog(); diagnostic::stop_allocation_bytes(); rational::whole_rational(); fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits::interval_scalar_needed(); diagnostic::decide_verdict(); }\n",
        );
    let policy = Policy {
        classes: Classes {
            by_file: &[],
            checker_crates: &["fsl-replay"],
            trusted_crates: &["fsl-replay-base"],
            ..BARE.classes
        },
        base: &[BaseRow {
            id: "B-12",
            modules: &[
                "fsl_replay_base::shared_wire",
                "fsl_replay_base::probability_certificate::document",
            ],
            prefix: "",
            extent: Extent::TypeItems,
            except: &[],
            recorded: ALLOWED,
            type_items: &[],
        }],
        ..BARE
    };
    let outcome = fixture.run(&policy);
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings.len(), 1, "{}", outcome.report());
    assert!(outcome.findings[0].contains(DENIED), "{}", outcome.report());
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_query_data_admits_only_the_named_type() {
    const QUERY_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &["reference_codec"],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &["fsl_eval::smt::query::SmtItem"],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod smt {
        pub mod query { pub struct SmtItem; pub fn encode_smt_query() {} }
        pub mod script { pub struct Term; }
    }",
    );
    fixture.checker(
        "use fsl_eval::smt::query::SmtItem;
use fsl_eval::smt::script::Term;
use fsl_eval::smt::query::encode_smt_query;
",
    );
    let outcome = fixture.run(&Policy {
        base: QUERY_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::smt::query::encode_smt_query outside the trusted base: fsl-replay/src/certificate.rs:3",
        "checker code names fsl_eval::smt::script::Term outside the trusted base: fsl-replay/src/certificate.rs:2",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_automaton_state_data_does_not_admit_its_semantic_methods() {
    const STATE_DATA: &[BaseRow] = &[BaseRow {
        id: "B-9",
        modules: &["fsl_eval::automaton"],
        prefix: "",
        extent: Extent::Recorded,
        except: &[],
        recorded: &[],
        type_items: &["fsl_eval::automaton::Configuration"],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod automaton {
        pub struct Configuration;
        impl Configuration { pub fn derive_state() {} }
    }",
    );
    fixture.checker(
        "use fsl_eval::automaton::Configuration;
pub fn derive() { Configuration::derive_state(); }
",
    );
    let outcome = fixture.run(&Policy {
        base: STATE_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::automaton::Configuration::derive_state outside the trusted base: fsl-replay/src/certificate.rs:2",
    ]);
}

#[trace("FR-1051-AC-9")]
#[test]
fn qsl_4417_kernel_automaton_data_keeps_the_recorded_base_extent() {
    let b9 = data::FSL
        .base
        .iter()
        .find(|row| row.id == "B-9")
        .expect("B-9 automaton row is present");
    assert_eq!(b9.recorded.len(), 27);
    assert_eq!(b9.type_items.len(), 20);
    assert!(b9
        .recorded
        .contains(&"fsl_eval_kernel::automaton::key::AutomatonStateKey"));
    assert!(b9
        .recorded
        .contains(&"fsl_eval_kernel::automaton::key::StateContext::canonical_bytes"));
    assert!(b9
        .type_items
        .contains(&"fsl_eval_kernel::automaton::key_state::Configuration"));
    assert!(!b9
        .recorded
        .iter()
        .chain(b9.type_items.iter())
        .any(|item| item.starts_with("fsl_eval::automaton::key::")
            || item.starts_with("fsl_eval::automaton::key_state::")));

    let b12 = data::FSL
        .base
        .iter()
        .find(|row| row.id == "B-12")
        .expect("B-12 native interface row is present");
    assert_eq!(b12.type_items.len(), 149);
    for item in [
        "fsl_eval_kernel::automaton::capture_vector::CaptureBound",
        "fsl_eval_kernel::automaton::capture_vector::CaptureVector",
        "fsl_eval_kernel::automaton::capture_vector::CapturedLane",
        "fsl_replay_certificate_check::certificate::zone_certificate::AbstractModelJoinSupply",
        "fsl_replay_base::model_check::subject_identity::SubjectIdentity",
        "fsl_replay_base::model_check::hyper_smt_outcome::ProductMember",
        "fsl_replay_base::model_check::hyper_smt_outcome::HyperProductIdentity",
        "fsl_eval::temporal::outcome::UndefinedEvaluation",
        "fsl_replay_base::plan_certificate_transport::TimedCertificateCell",
        "fsl_eval::temporal::ActivationObservation",
        "fsl_eval_kernel::automaton::timed_claim_funding::TimedClaimError",
        "fsl_eval_kernel::key::StateKeyError",
        "fsl_replay_base::model_check::subject_identity::settlement_scope::ScopeProjectionError",
    ] {
        assert!(b12.type_items.contains(&item), "missing {item}");
    }
    assert!(!b12
        .type_items
        .iter()
        .any(|item| item.starts_with("fsl_eval::automaton::capture_vector::")));
    let b15 = data::FSL
        .base
        .iter()
        .find(|row| row.id == "B-15")
        .expect("B-15 shared task-transition data row is present");
    assert_eq!(b15.type_items.len(), 3);
    assert_eq!(b12.type_items.len() + b15.type_items.len(), 152);
    assert!(b15
        .type_items
        .contains(&"fsl_foundation::task_transition::TaskTransitionAction"));
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_measure_data_does_not_admit_transition_validation_or_encode() {
    const MEASURE_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &["reference_codec"],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval::probabilistic::MeasurePlan",
            "fsl_eval::probabilistic::key::MeasureProductKey",
        ],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod probabilistic {
    pub struct MeasurePlan;
    impl MeasurePlan { pub fn start() {} }
    pub mod key {
        pub struct MeasureProductKey;
        impl MeasureProductKey { pub fn validate() {} }
        impl filament_canonical::Encode for MeasureProductKey { fn encode_into() {} }
    }
}",
    );
    fixture.checker(
        "use fsl_eval::probabilistic::MeasurePlan;
use fsl_eval::probabilistic::key::MeasureProductKey;
pub fn probe() {
    MeasurePlan::start();
    MeasureProductKey::validate();
    MeasureProductKey::encode_into();
}",
    );
    let outcome = fixture.run(&Policy {
        base: MEASURE_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::probabilistic::MeasurePlan::start outside the trusted base: fsl-replay/src/certificate.rs:4",
        "checker code names fsl_eval::probabilistic::key::MeasureProductKey::encode_into outside the trusted base: fsl-replay/src/certificate.rs:6",
        "checker code names fsl_eval::probabilistic::key::MeasureProductKey::validate outside the trusted base: fsl-replay/src/certificate.rs:5",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-7", "FR-1051-AC-8")]
#[test]
fn hybrid_plan_proof_items_do_not_reclassify_the_producer_schedule_writer() {
    let fixture = Fixture::new();
    fixture.write("fsl-replay/src/lib.rs", "pub mod hybrid;");
    fixture.write("fsl-replay/src/hybrid.rs", "pub mod provider;");
    fixture.write(
        "fsl-replay/src/hybrid/provider.rs",
        "pub struct HybridPlanAnswer;
impl HybridPlanAnswer {
    pub fn check_exact_certificate() {}
    pub fn check_trace_bounds() {}
}
pub struct HybridPlanSchedule;
impl HybridPlanSchedule { pub fn elapsed() {} pub fn to_wire() {} }
fn check_exact_hybrid_plan_certificate() {}
fn plan_certificate() {}
fn plan_check_bounds() {}
fn judged() {}
fn read_judged() {}
fn exact_hybrid_plan_initial_state() {}
fn certificate_refusal() {}
fn point() {}
fn mode_at_boundary() {}
",
    );
    let index = Index::load(fixture.0.path(), |_| true).unwrap();
    let checker = super::Check {
        policy: &data::FSL,
        index,
        items: std::collections::HashMap::new(),
        entries: std::collections::BTreeSet::new(),
        codec: std::collections::BTreeSet::new(),
    };
    for name in [
        "HybridPlanAnswer::check_exact_certificate",
        "check_exact_hybrid_plan_certificate",
        "plan_certificate",
        "plan_check_bounds",
        "judged",
        "read_judged",
        "exact_hybrid_plan_initial_state",
        "certificate_refusal",
        "point",
        "mode_at_boundary",
    ] {
        let path = format!("fsl_replay::hybrid::provider::{name}");
        let item = checker
            .index
            .values
            .iter()
            .find(|value| value.item.path == path)
            .expect("the actual registered checker item exists in the fixture");
        assert_eq!(
            checker.item_class(&item.item),
            Some(super::Class::Checker),
            "{path}"
        );
    }
    for name in [
        "HybridPlanAnswer::check_trace_bounds",
        "HybridPlanSchedule::elapsed",
        "HybridPlanSchedule::to_wire",
    ] {
        let path = format!("fsl_replay::hybrid::provider::{name}");
        let item = checker
            .index
            .values
            .iter()
            .find(|value| value.item.path == path)
            .expect("the nearby producer item exists in the fixture");
        assert_eq!(
            checker.item_class(&item.item),
            Some(super::Class::Producer),
            "{path}"
        );
    }
}

#[trace("FR-1051-AC-1", "FR-1051-AC-2", "FR-1051-AC-8")]
#[test]
fn moved_probabilistic_types_are_admitted_without_admitting_kernel_logic() {
    const PROBABILISTIC_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval_kernel::probabilistic::MeasurePlan",
            "fsl_eval_kernel::probabilistic::MonitorState",
        ],
    }];
    let fixture = Fixture::new();
    fixture.probabilistic_kernel();
    fixture.checker(
        "use fsl_eval::probabilistic::MeasurePlan;\n\
         use fsl_eval::probabilistic::MonitorState;\n\
         pub fn probe(_: (MeasurePlan, MonitorState)) {\n\
             fsl_eval_kernel::probabilistic::advance();\n\
         }\n",
    );
    let outcome = fixture.run(&Policy {
        base: PROBABILISTIC_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(
        outcome.findings,
        ["checker code names fsl_eval_kernel::probabilistic::advance outside the trusted base: fsl-replay/src/certificate.rs:4"]
    );
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn shared_task_transition_types_admit_data_but_not_methods() {
    let fixture = Fixture::new();
    fixture.write(
        "fsl-foundation/src/lib.rs",
        "pub mod task_transition {\n    pub struct TaskTransitionIdentity;\n    pub enum TaskTransitionAction { Activate }\n    impl TaskTransitionAction { pub fn validate() {} }\n    pub enum TaskProductTransition { TerminalStutter }\n}",
    );
    let index = Index::load(fixture.0.path(), |_| true).unwrap();
    let checker = Check {
        policy: &data::FSL,
        index,
        items: std::collections::HashMap::new(),
        entries: std::collections::BTreeSet::new(),
        codec: std::collections::BTreeSet::new(),
    };
    for path in [
        "fsl_foundation::task_transition::TaskProductTransition",
        "fsl_foundation::task_transition::TaskTransitionAction",
        "fsl_foundation::task_transition::TaskTransitionIdentity",
    ] {
        let item = checker
            .index
            .types
            .iter()
            .find(|item| item.item.path == path)
            .expect("the actual policy's shared data type exists in the fixture")
            .item
            .clone();
        assert!(
            checker.in_base(&Named {
                path: item.path.clone(),
                kind: Some(item.kind),
                item: Some(item),
            }),
            "the actual policy admits {path}"
        );
    }
    let method = checker
        .index
        .values
        .iter()
        .find(|item| {
            item.item.path == "fsl_foundation::task_transition::TaskTransitionAction::validate"
        })
        .expect("the fixture's behavior method exists")
        .item
        .clone();
    assert!(
        !checker.in_base(&Named {
            path: method.path.clone(),
            kind: Some(method.kind),
            item: Some(method),
        }),
        "the actual policy rejects methods nested under B-15"
    );
}

#[trace("FR-1051-AC-1", "FR-1051-AC-2", "FR-1051-AC-8")]
#[test]
fn native_fairness_data_does_not_admit_loop_or_graph_judgments() {
    const FAIRNESS_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval_kernel::fairness::constraint::Constraint",
            "fsl_eval_kernel::fairness::lasso::LoopStep",
            "fsl_eval_kernel::fairness::graph::Identity",
            "fsl_eval_kernel::fairness::graph::EdgeLabel",
        ],
    }];
    let fixture = Fixture::new();
    fixture.fairness_kernel();
    fixture.checker(
        "use fsl_eval::fairness::Constraint;
use fsl_eval::fairness::LoopStep;
use fsl_eval::fairness::{Identity, EdgeLabel};
pub fn probe() {
    let _ = LoopStep::new([Identity::new(7)], EdgeLabel::Stutter);
    Constraint::is_taken_by();
    fsl_eval::fairness::components();
    fsl_eval::fairness::is_live();
    fsl_eval::fairness::check_loop();
    fsl_eval::fairness::analyze();
}",
    );
    const CONSTRUCTORS: &[(&str, &str)] = &[
        ("fsl_eval_kernel::fairness::graph::Identity::new", "C-2"),
        ("fsl_eval_kernel::fairness::lasso::LoopStep::new", "C-2"),
    ];
    for constructor in CONSTRUCTORS {
        assert!(data::FSL.codec.contains(constructor));
    }
    fixture.analyze(
        "pub fn supplied() { let _ = fsl_eval::fairness::LoopStep::new(
        [fsl_eval::fairness::Identity::new(7)], fsl_eval::fairness::EdgeLabel::Stutter); }",
    );
    let outcome = fixture.run(&Policy {
        base: FAIRNESS_DATA,
        codec: CONSTRUCTORS,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval_kernel::fairness::constraint::Constraint::is_taken_by outside the trusted base: fsl-replay/src/certificate.rs:6",
        "function fsl_eval_kernel::fairness::lasso::check_loop is shared outside the trusted base: checker code at fsl-replay/src/certificate.rs:9, producer code at fsl-eval-kernel/src/lib.rs:21",
        "function fsl_eval_kernel::fairness::refine::analyze is shared outside the trusted base: checker code at fsl-replay/src/certificate.rs:10, producer code at fsl-eval-kernel/src/lib.rs:22",
        "function fsl_eval_kernel::fairness::scc::components is shared outside the trusted base: checker code at fsl-replay/src/certificate.rs:7, producer code at fsl-eval-kernel/src/lib.rs:23",
        "function fsl_eval_kernel::fairness::scc::is_live is shared outside the trusted base: checker code at fsl-replay/src/certificate.rs:8, producer code at fsl-eval-kernel/src/lib.rs:23",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_deadline_data_does_not_admit_monitor_progression() {
    const DEADLINE_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval::probabilistic::DeadlineKind",
            "fsl_eval::probabilistic::TimedOperatorState",
            "fsl_eval::probabilistic::MonitorState",
        ],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod probabilistic {
pub enum DeadlineKind { Eventually }
pub struct TimedOperatorState;
pub struct MonitorState;
impl MonitorState { pub fn is_decided() {} }
}",
    );
    fixture.checker(
        "use fsl_eval::probabilistic::{DeadlineKind, TimedOperatorState, MonitorState};
pub fn probe() { MonitorState::is_decided(); }
",
    );
    let outcome = fixture.run(&Policy {
        base: DEADLINE_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::probabilistic::MonitorState::is_decided outside the trusted base: fsl-replay/src/certificate.rs:2",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn a_native_query_function_cannot_be_declared_as_type_data() {
    const BAD_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &["reference_codec"],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &["fsl_eval::smt::encode"],
    }];
    let fixture = Fixture::new();
    fixture.write("fsl-eval/src/lib.rs", "pub mod smt { pub fn encode() {} }");
    fixture.checker("use fsl_eval::smt::encode;\n");
    let outcome = fixture.run(&Policy {
        base: BAD_DATA,
        ..BARE
    });
    assert!(has(
        &outcome.errors,
        "B-12 native type fsl_eval::smt::encode: is not a type item"
    ));
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::smt::encode outside the trusted base: fsl-replay/src/certificate.rs:1",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_value_state_does_not_admit_evaluation_or_collection_transitions() {
    const VALUE_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &["reference_codec"],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval::value::collections::Spec",
            "fsl_eval::value::collections::Iteration",
            "fsl_eval::value::expression::causes::ModelQueryRefusal",
        ],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod value {
    pub mod collections {
        pub struct Spec; impl Spec { pub fn new() {} }
        pub struct Iteration; impl Iteration { pub fn start() {} }
    }
    pub mod expression {
        pub fn evaluate_expression() {}
        pub mod causes {
            pub struct ModelQueryRefusal;
            impl ModelQueryRefusal { pub fn from() {} }
        }
    }
}",
    );
    fixture.checker(
        "use fsl_eval::value::collections::Spec;
use fsl_eval::value::collections::Iteration;
use fsl_eval::value::expression::causes::ModelQueryRefusal;
pub fn probe() {
    Spec::new();
    Iteration::start();
    ModelQueryRefusal::from();
    fsl_eval::value::expression::evaluate_expression();
}",
    );
    let outcome = fixture.run(&Policy {
        base: VALUE_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::value::collections::Iteration::start outside the trusted base: fsl-replay/src/certificate.rs:6",
        "checker code names fsl_eval::value::collections::Spec::new outside the trusted base: fsl-replay/src/certificate.rs:5",
        "checker code names fsl_eval::value::expression::causes::ModelQueryRefusal::from outside the trusted base: fsl-replay/src/certificate.rs:7",
        "checker code names fsl_eval::value::expression::evaluate_expression outside the trusted base: fsl-replay/src/certificate.rs:8",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_task_records_do_not_admit_plan_or_rank_derivation() {
    const TASK_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &["reference_codec"],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval::simulation::model::task_automaton::TaskControl",
            "fsl_eval::simulation::model::task_product::TaskProductPlan",
            "fsl_eval::simulation::model::task_product::TaskProductJob",
            "fsl_foundation::task_transition::TaskTransitionIdentity",
            "fsl_eval::simulation::model::task_product::TaskProductReplayRefusal",
            "fsl_eval::simulation::model::task_product::TaskProductStateKeyRefusal",
            "fsl_eval::simulation::model::task_product::TaskProductTrace",
            "fsl_foundation::task_transition::TaskProductTransition",
        ],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod simulation { pub mod model {
    pub mod task_automaton { pub struct TaskControl; impl TaskControl { pub fn rank() {} } }
    pub mod task_product {
        pub struct TaskProductPlan; impl TaskProductPlan { pub fn new() {} }
        pub struct TaskProductJob;
        pub struct TaskTransitionIdentity;
        pub enum TaskProductReplayRefusal { Transition }
        pub enum TaskProductStateKeyRefusal { Source }
        pub struct TaskProductTrace;
        pub enum TaskProductTransition { TerminalStutter }
        pub struct TaskProductSystem;
        impl TaskProductSystem { pub fn replay_trace_observed() {} }
    }
} }",
    );
    fixture.checker(
        "use fsl_eval::simulation::model::task_automaton::TaskControl;
use fsl_eval::simulation::model::task_product::{TaskProductPlan, TaskProductJob};
use fsl_foundation::task_transition::{TaskTransitionIdentity, TaskProductTransition};
use fsl_eval::simulation::model::task_product::{TaskProductReplayRefusal, TaskProductStateKeyRefusal, TaskProductTrace};
pub fn probe() { TaskControl::rank(); TaskProductPlan::new(); }
pub fn replay() { fsl_eval::simulation::model::task_product::TaskProductSystem::replay_trace_observed(); }",
    );
    let outcome = fixture.run(&Policy {
        base: TASK_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::simulation::model::task_automaton::TaskControl::rank outside the trusted base: fsl-replay/src/certificate.rs:5",
        "checker code names fsl_eval::simulation::model::task_product::TaskProductPlan::new outside the trusted base: fsl-replay/src/certificate.rs:5",
        "checker code names fsl_eval::simulation::model::task_product::TaskProductSystem outside the trusted base: fsl-replay/src/certificate.rs:6",
        "checker code names fsl_eval::simulation::model::task_product::TaskProductSystem::replay_trace_observed outside the trusted base: fsl-replay/src/certificate.rs:6",
    ]);
}

#[trace("FR-1051-AC-2", "FR-1051-AC-8")]
#[test]
fn literal_vertex_assembly_does_not_admit_graph_construction() {
    const VERTEX_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &["fsl_eval_kernel::fairness::graph::Vertex"],
    }];
    let fixture = Fixture::new();
    fixture.fairness_kernel();
    const CALLS: &str = "pub fn probe() {
    fsl_eval::fairness::Vertex::new(0);
    fsl_eval::fairness::Graph::new();
}";
    fixture.checker(CALLS).analyze(CALLS);
    let outcome = fixture.run(&Policy {
        base: VERTEX_DATA,
        codec: &[("fsl_eval_kernel::fairness::graph::Vertex::new", "C-2")],
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval_kernel::fairness::graph::Graph outside the trusted base: fsl-replay/src/certificate.rs:3",
        "function fsl_eval_kernel::fairness::graph::Graph::new is shared outside the trusted base: checker code at fsl-replay/src/certificate.rs:3, producer code at fsl-analyze/src/lib.rs:3",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_outcomes_do_not_admit_reading_or_loop_proof_judgments() {
    const OUTCOMES: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval::hyper::closed::ClosedVerdict",
            "fsl_eval::hyper::finite::FiniteFalseTuple",
            "fsl_eval::temporal::outcome::TemporalOutcome",
            "fsl_eval::temporal::outcome::TemporalRefusal",
            "fsl_eval::simulation::reduction::ConstraintValue",
            "fsl_eval::simulation::protocol::ProtocolLoopProofFailure",
        ],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod hyper {
pub mod closed { pub enum ClosedVerdict { Holds } pub fn judge_closed_tuple() {} }
pub mod finite { pub struct FiniteFalseTuple; pub fn replays_finite_refutation() {} }
}
pub mod temporal { pub mod outcome {
pub enum TemporalOutcome { Holds } impl TemporalOutcome { pub fn category() {} }
pub enum TemporalRefusal { EmptyTrace } impl TemporalRefusal { pub fn catalog_code() {} }
} pub mod observed { pub fn evaluate_observed() {} } }
pub mod simulation {
pub mod reduction { pub enum ConstraintValue { Holds } pub struct Permutation; impl Permutation { pub fn compose() {} } }
pub mod protocol { pub enum ProtocolLoopProofFailure { Undefined } pub struct ProtocolSystem; impl ProtocolSystem { pub fn new_with_loop_proof() {} } }
}",
    );
    fixture.checker(
        "use fsl_eval::hyper::{closed::ClosedVerdict, finite::FiniteFalseTuple};
use fsl_eval::temporal::outcome::{TemporalOutcome, TemporalRefusal};
use fsl_eval::simulation::{reduction::ConstraintValue, protocol::ProtocolLoopProofFailure};
pub fn probe() {
    fsl_eval::hyper::closed::judge_closed_tuple();
    fsl_eval::hyper::finite::replays_finite_refutation();
    let _ = TemporalRefusal::EmptyTrace;
    TemporalRefusal::catalog_code();
    fsl_eval::temporal::observed::evaluate_observed();
    TemporalOutcome::category();
    fsl_eval::simulation::reduction::Permutation::compose();
    fsl_eval::simulation::protocol::ProtocolSystem::new_with_loop_proof();
}",
    );
    let outcome = fixture.run(&Policy {
        base: OUTCOMES,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings.len(), 9, "{}", outcome.report());
    for item in [
        "fsl_eval::hyper::closed::judge_closed_tuple",
        "fsl_eval::hyper::finite::replays_finite_refutation",
        "fsl_eval::temporal::outcome::TemporalOutcome::category",
        "fsl_eval::temporal::outcome::TemporalRefusal::catalog_code",
        "fsl_eval::temporal::observed::evaluate_observed",
        "fsl_eval::simulation::reduction::Permutation outside",
        "fsl_eval::simulation::reduction::Permutation::compose",
        "fsl_eval::simulation::protocol::ProtocolSystem outside",
        "fsl_eval::simulation::protocol::ProtocolSystem::new_with_loop_proof",
    ] {
        assert!(
            outcome
                .findings
                .iter()
                .any(|finding| finding.contains(item)),
            "{}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-2")]
#[test]
fn a_function_named_by_both_sides_is_reported_with_a_site_on_each() {
    let fixture = Fixture::new();
    fixture
        .checker("pub fn f() -> u32 {\n    fsl_eval::probabilistic::MeasurePlan::derive()\n}\n")
        .analyze(
            "use fsl_eval::probabilistic::MeasurePlan as Plan;
pub fn g() -> u32 {
    Plan::derive()
}
",
        );
    let outcome = fixture.run(&BARE);
    assert!(
        has(
            &outcome.findings,
            "function fsl_eval::probabilistic::MeasurePlan::derive is shared outside the trusted \
             base: checker code at fsl-replay/src/certificate.rs:2, producer code at \
             fsl-analyze/src/lib.rs:3"
        ),
        "{}",
        outcome.report()
    );
}

#[trace("FR-1051-AC-2")]
#[test]
fn a_one_sided_or_codec_function_is_not_reported() {
    let fixture = Fixture::new();
    fixture
        .checker("pub fn f() {}\n")
        .analyze("pub fn g() {\n    fsl_eval::probabilistic::step();\n}\n");
    let one_side = fixture.run(&BARE);
    assert!(one_side.passed(), "{}", one_side.report());

    fixture.checker("pub fn f() {\n    fsl_eval::probabilistic::step();\n}\n");
    let codec = Policy {
        codec: &[("fsl_eval::probabilistic::step", "C-4")],
        ..BARE
    };
    let outcome = fixture.run(&codec);
    assert!(outcome.passed(), "{}", outcome.report());
}

const DOCUMENT: &str = "pub struct Certificate;
pub fn check_probability_certificate_document() {}
pub fn write_probability_certificate() {}
pub fn derive_rank() {}
";

#[trace("FR-1051-AC-3", "FR-1051-AC-8")]
#[test]
fn supplied_contract_locus_does_not_admit_contract_derivation() {
    let fixture = Fixture::new();
    fixture.write("fsl-replay/src/lib.rs", "pub mod contract_check;\n");
    fixture.write(
        "fsl-replay/src/contract_check.rs",
        "pub struct DocumentLocus(usize);
impl DocumentLocus { pub fn new(node: usize) -> Self { Self(node) } }
pub fn derive_counterexample() {}",
    );
    fixture.analyze(
        "pub fn probe() {
    fsl_replay::contract_check::DocumentLocus::new(0);
    fsl_replay::contract_check::derive_counterexample();
}",
    );
    let outcome = fixture.run(&Policy {
        codec: &[("fsl_replay::contract_check::DocumentLocus::new", "C-2")],
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "producer code names checker item fsl_replay::contract_check::derive_counterexample, neither a check entry nor a codec function: fsl-analyze/src/lib.rs:3",
    ]);
}

const DOCUMENT_POLICY: Policy = Policy {
    routes: &["R-1"],
    check_entries: &[(
        "fsl_replay::certificate::check_probability_certificate_document",
        &["R-1"],
    )],
    codec: &[(
        "fsl_replay::certificate::write_probability_certificate",
        "C-2",
    )],
    ..BARE
};

#[trace("FR-1051-AC-3")]
#[test]
fn producer_code_names_checker_code_only_through_entries_codec_and_types() {
    let fixture = Fixture::new();
    fixture.checker(DOCUMENT).analyze(
        "use fsl_replay::certificate::{
    check_probability_certificate_document, write_probability_certificate, Certificate,
};
",
    );
    let allowed = fixture.run(&DOCUMENT_POLICY);
    assert!(allowed.passed(), "{}", allowed.report());

    fixture.analyze("pub fn g() {\n    fsl_replay::certificate::derive_rank();\n}\n");
    let outcome = fixture.run(&DOCUMENT_POLICY);
    assert_eq!(
        outcome.findings,
        [
            "producer code names checker item fsl_replay::certificate::derive_rank, neither a \
             check entry nor a codec function: fsl-analyze/src/lib.rs:2"
        ]
    );
}

#[trace("FR-1051-AC-4")]
#[test]
fn a_check_entry_taking_a_producer_built_value_fails() {
    let fixture = Fixture::new();
    fixture.checker(
        "use fsl_eval::simulation::model::{ModelLetters, ModelSystem};
pub struct Request<'a> {
    pub system: &'a ModelSystem,
}
pub struct Checker {
    system: ModelSystem,
}
pub struct MeasurePlan;
pub struct FiniteQuantifier;
pub struct AutomatonStateKey;
impl Checker {
    pub fn on_self(&self) {}
}
pub fn by_parameter(system: &ModelSystem) {}
pub fn by_field(request: Request<'_>) {}
pub fn by_closure(item_of: impl Fn(u32) -> u32) {}
pub fn by_generic<L: ModelLetters>(letters: L) {}
pub fn by_object(letters: &dyn ModelLetters) {}
pub fn by_behaviour(plan: &MeasurePlan) {}
pub fn by_reading(quantifiers: &[FiniteQuantifier]) {}
pub fn clean(bytes: &[u8], key: AutomatonStateKey) {}
",
    );
    let policy = Policy {
        routes: &["R-1"],
        check_entries: &[
            ("fsl_replay::certificate::Checker::on_self", &["R-1"]),
            ("fsl_replay::certificate::by_parameter", &["R-1"]),
            ("fsl_replay::certificate::by_field", &["R-1"]),
            ("fsl_replay::certificate::by_closure", &["R-1"]),
            ("fsl_replay::certificate::by_generic", &["R-1"]),
            ("fsl_replay::certificate::by_object", &["R-1"]),
            ("fsl_replay::certificate::by_behaviour", &["R-1"]),
            ("fsl_replay::certificate::by_reading", &["R-1"]),
            ("fsl_replay::certificate::clean", &["R-1"]),
        ],
        ..BARE
    };
    let outcome = fixture.run(&policy);
    let entry = "check entry fsl_replay::certificate";
    assert_eq!(
        outcome.findings,
        [
            format!(
                "{entry}::Checker::on_self takes producer-built ModelSystem through self.system"
            ),
            format!("{entry}::by_parameter takes producer-built ModelSystem through system"),
            format!("{entry}::by_field takes producer-built ModelSystem through request.system"),
            format!("{entry}::by_closure takes producer-built closure through item_of"),
            format!("{entry}::by_generic takes producer-built ModelLetters through letters"),
            format!("{entry}::by_object takes producer-built ModelLetters through letters"),
            format!("{entry}::by_behaviour takes producer-built MeasurePlan through plan"),
            format!(
                "{entry}::by_reading takes producer-built FiniteQuantifier through quantifiers"
            ),
        ]
    );
}

/// Only the resolved standard marker may carry callback-shaped variance arguments.
#[trace("FR-1051-AC-4")]
#[test]
fn authority_markers_are_not_stored_callbacks() {
    let fixture = Fixture::new();
    let policy = Policy {
        check_entries: &[("fsl_replay::certificate::check", &["R-1"])],
        routes: &["R-1"],
        ..BARE
    };
    for marker in [
        "std::marker::PhantomData<fn(A) -> A>",
        "core::marker::PhantomData<fn(A) -> A>",
        "PhantomData<fn(A) -> A>",
        "Marker<fn(A) -> A>",
        "markers::PhantomData<fn(A) -> A>",
    ] {
        fixture.checker(&format!(
            "use std::marker::PhantomData;
             use std::marker::PhantomData as Marker;
             use core::marker as markers;
             pub struct Record<A> {{ marker: {marker} }}
             pub fn check(record: Record<u32>) {{}}"
        ));
        let outcome = fixture.run(&policy);
        assert!(outcome.passed(), "{marker}: {}", outcome.report());
    }
    for (declaration, field) in [
        ("", "fn(u32) -> u32"),
        (
            "pub struct PhantomData<T> { value: T }",
            "PhantomData<fn(u32) -> u32>",
        ),
        (
            "mod fake { pub struct PhantomData<T> { value: T } } use fake::PhantomData;",
            "PhantomData<fn(u32) -> u32>",
        ),
        (
            "mod std { pub mod marker { pub struct PhantomData<T> { value: T } } }",
            "std::marker::PhantomData<fn(u32) -> u32>",
        ),
    ] {
        fixture.checker(&format!(
            "{declaration}
             pub struct Record {{ callback: {field} }}
             pub fn check(record: Record) {{}}"
        ));
        let outcome = fixture.run(&policy);
        assert!(
            outcome
                .findings
                .iter()
                .any(|finding| finding.contains("fn pointer")),
            "{field}: {}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-5")]
#[test]
fn sharing_through_every_naming_form_is_reported() {
    let finding = "checker code names fsl_eval::probabilistic::step outside the trusted base: \
                   fsl-replay/src/certificate.rs";
    for (source, line) in [
        (
            "#[cfg(feature = \"test-support\")]\npub fn f() {\n    fsl_eval::probabilistic::step();\n}\n",
            3,
        ),
        (
            "pub fn f() {\n    assert_eq!((), fsl_eval::probabilistic::step());\n}\n",
            2,
        ),
        (
            "use fsl_eval::probabilistic::*;\npub fn f() {\n    step();\n}\n",
            3,
        ),
        (
            "use fsl_eval::probabilistic as measure;\npub fn f() {\n    measure::step();\n}\n",
            3,
        ),
        (
            "use fsl_eval::shim::advance;\npub fn f() {\n    advance();\n}\n",
            1,
        ),
    ] {
        let fixture = Fixture::new();
        fixture.checker(source).write(
            "fsl-eval/src/lib.rs",
            &format!(
                "{EVAL}pub mod shim {{\n    pub use crate::probabilistic::step as advance;\n}}\n"
            ),
        );
        let outcome = fixture.run(&BARE);
        let expected = if line == 1 {
            // The use leaf and the call each name the re-exported item.
            format!("{finding}:1 (+1 more)")
        } else {
            format!("{finding}:{line}")
        };
        assert_eq!(outcome.findings, [expected], "{source}");
    }
}

#[trace("FR-1051-AC-2", "FR-1051-AC-5")]
#[test]
fn a_module_does_not_hide_the_function_of_the_same_name() {
    let eval = format!(
        "{EVAL}pub mod shim {{\n    mod advance {{\n        pub fn advance() {{}}\n    }}\n    \
         pub use advance::advance;\n}}\n"
    );
    for source in [
        "pub fn f() {\n    fsl_eval::shim::advance();\n}\n",
        "use fsl_eval::shim::advance;\npub fn f() {\n    advance();\n}\n",
        "use fsl_eval::shim;\npub fn f() {\n    shim::advance();\n}\n",
    ] {
        let fixture = Fixture::new();
        fixture
            .write("fsl-eval/src/lib.rs", &eval)
            .checker(source)
            .analyze("pub fn g() {\n    fsl_eval::shim::advance();\n}\n");
        let outcome = fixture.run(&BARE);
        assert_eq!(outcome.findings.len(), 1, "{source}: {}", outcome.report());
        assert!(
            outcome.findings[0].starts_with(
                "function fsl_eval::shim::advance::advance is shared outside the trusted base: "
            ),
            "{source}: {}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-3", "FR-1051-AC-5")]
#[test]
fn a_function_path_in_a_serde_attribute_is_a_naming() {
    for attribute in [
        "serde(default = \"fsl_replay::certificate::derive_rank\")",
        "serde(serialize_with = \"fsl_replay::certificate::derive_rank\")",
        "cfg_attr(feature = \"x\", serde(deserialize_with = \"fsl_replay::certificate::derive_rank\"))",
        "serde(with = \"fsl_replay::certificate\")",
    ] {
        let fixture = Fixture::new();
        fixture
            .checker(
                "pub fn derive_rank() {}\npub fn serialize() {}\npub fn deserialize() {}\n",
            )
            .analyze(&format!("pub struct Wire {{\n    #[{attribute}]\n    pub x: u32,\n}}\n"));
        let outcome = fixture.run(&BARE);
        assert!(!outcome.findings.is_empty(), "{attribute}");
        assert!(
            outcome.findings.iter().all(|finding| finding
                .starts_with("producer code names checker item fsl_replay::certificate::")
                && finding.ends_with("fsl-analyze/src/lib.rs:2")),
            "{attribute}: {}",
            outcome.report()
        );
    }
}

#[trace("FR-1051-AC-4")]
#[test]
fn a_producer_built_value_inside_another_type_is_found() {
    let fixture = Fixture::new();
    fixture
        .checker(
            "use crate::planner::{Imported, Wrapper};
use fsl_eval::simulation::model::{ModelLetters, ModelSystem};
use std::sync::Arc;
type Shared = Arc<ModelSystem>;
pub trait ProbeLetters: ModelLetters {}
pub struct OwnLetters;
impl ModelLetters for OwnLetters {}
pub fn by_wrapper(wrapper: &Wrapper) {}
pub fn by_alias(shared: &Shared) {}
pub fn by_imported_alias(shared: &Imported) {}
pub fn by_subtrait(letters: &dyn ProbeLetters) {}
pub fn by_implementation(letters: &crate::planner::Letters) {}
pub fn clean(own: &OwnLetters, package: &crate::planner::CheckedPackage) {}
",
        )
        .write(
            "fsl-replay/src/lib.rs",
            "pub mod certificate;\npub mod planner;\n",
        )
        .write(
            "fsl-replay/src/planner.rs",
            "use fsl_eval::simulation::model::{ModelLetters, ModelSystem};
use std::sync::Arc;
pub struct Wrapper {
    pub system: ModelSystem,
}
pub type Imported = Arc<ModelSystem>;
pub struct Letters;
impl ModelLetters for Letters {}
pub struct CheckedPackage;
impl ModelLetters for CheckedPackage {}
",
        );
    let policy = Policy {
        routes: &["R-1"],
        check_entries: &[
            ("fsl_replay::certificate::by_wrapper", &["R-1"]),
            ("fsl_replay::certificate::by_alias", &["R-1"]),
            ("fsl_replay::certificate::by_imported_alias", &["R-1"]),
            ("fsl_replay::certificate::by_subtrait", &["R-1"]),
            ("fsl_replay::certificate::by_implementation", &["R-1"]),
            ("fsl_replay::certificate::clean", &["R-1"]),
        ],
        ..BARE
    };
    let outcome = fixture.run(&policy);
    let entry = "check entry fsl_replay::certificate";
    let taken: Vec<&String> = outcome
        .findings
        .iter()
        .filter(|finding| finding.starts_with(entry))
        .collect();
    assert_eq!(
        taken,
        [
            &format!("{entry}::by_wrapper takes producer-built ModelSystem through wrapper.system"),
            &format!("{entry}::by_alias takes producer-built ModelSystem through shared"),
            &format!("{entry}::by_imported_alias takes producer-built ModelSystem through shared"),
            &format!("{entry}::by_subtrait takes producer-built ModelLetters through letters"),
            &format!("{entry}::by_implementation takes producer-built Letters through letters"),
        ]
    );
}

#[trace("FR-1051-AC-5")]
#[test]
fn test_only_code_is_not_read() {
    let fixture = Fixture::new();
    fixture.checker(
        "#[cfg(test)]
mod tests;
#[cfg(any(test, kani))]
pub fn f() {
    fsl_eval::probabilistic::step();
}
",
    );
    fixture.write(
        "fsl-replay/src/certificate/tests.rs",
        "use fsl_eval::probabilistic::step;\n",
    );
    let outcome = fixture.run(&BARE);
    assert!(outcome.passed(), "{}", outcome.report());
}

#[trace("FR-1051-AC-6")]
#[test]
fn a_crate_or_file_in_no_class_or_two_fails() {
    let fixture = Fixture::new();
    fixture.write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"fsl-eval\", \"fsl-replay\", \"fsl-analyze\", \"fsl-new\"]\nresolver = \"2\"\n",
    );
    fixture.package("fsl-new", "");
    fixture.write("fsl-new/src/lib.rs", "");
    fixture.write("fsl-replay/build.rs", "fn main() {}\n");
    fixture.write("fsl-replay/src/lib.rs", "mod new_checker;\n");
    fixture.write("fsl-replay/src/new_checker.rs", "pub fn check() {}\n");
    let outcome = fixture.run(&BARE);
    assert_eq!(
        outcome.errors,
        [
            "crate fsl-new is in no class",
            "file fsl-replay/src/new_checker.rs is in no class",
            "file fsl-replay/build.rs is in no class",
        ]
    );

    const TWICE: Classes = Classes {
        settling_files: &["certificate.rs"],
        tool_crates: &["fsl-analyze", "fsl-new"],
        ..data::FSL.classes
    };
    fixture.checker("pub fn f() {}\n");
    fs::remove_file(fixture.0.path().join("fsl-replay/build.rs")).unwrap();
    let outcome = fixture.run(&Policy {
        classes: TWICE,
        ..BARE
    });
    assert_eq!(
        outcome.errors,
        [
            "crate fsl-analyze is in two classes",
            "file fsl-replay/src/certificate.rs is in two classes",
        ]
    );
}

#[trace("FR-1051-AC-2", "FR-1051-AC-3", "FR-1051-AC-6")]
#[test]
fn probability_launcher_is_producer_only_at_its_binary_root() {
    let fixture = Fixture::new();
    fixture.write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"tools/fsl-probability-check\"]\nresolver = \"2\"\n",
    );
    fixture.write(
        "tools/fsl-probability-check/Cargo.toml",
        r#"[package]
name = "fsl-probability-check"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "fsl-probability-check"
path = "src/launcher.rs"
"#,
    );
    fixture.write(
        "tools/fsl-probability-check/src/lib.rs",
        "pub fn decide() {}",
    );
    fixture.write(
        "tools/fsl-probability-check/src/launcher.rs",
        "fn main() { fsl_probability_check::decide(); }",
    );
    let outcome = fixture.run(&BARE);
    assert_eq!(outcome.findings.len(), 1, "{}", outcome.report());
    assert!(outcome
        .report()
        .contains("producer code names checker item fsl_probability_check::decide"));

    // The same file included by the library must remain under checker coverage.
    fixture.write(
        "tools/fsl-probability-check/src/lib.rs",
        "mod launcher; pub fn decide() {}",
    );
    fixture.write(
        "tools/fsl-probability-check/src/launcher.rs",
        "fn main() {}",
    );
    let index = Index::load(fixture.0.path(), |_| true).unwrap();
    let checker = Check {
        policy: &BARE,
        index,
        items: std::collections::HashMap::new(),
        entries: std::collections::BTreeSet::new(),
        codec: std::collections::BTreeSet::new(),
    };
    let mut seen = Vec::new();
    for (module, record) in checker.index.modules.iter().enumerate() {
        if checker.index.file_of(module).ends_with("/launcher.rs") {
            seen.push((record.path.clone(), checker.file_classes(module)));
        }
    }
    assert_eq!(seen.len(), 2);
    assert!(seen.contains(&(
        "fsl_probability_check::launcher".to_owned(),
        vec![super::Class::Checker]
    )));
    assert!(seen.contains(&(
        "fsl_probability_check#fsl_probability_check".to_owned(),
        vec![super::Class::Producer]
    )));
}

const SHARED_ROWS: &[ExceptionRow] = &[ExceptionRow {
    id: "S-3",
    rule: Rule::SharedSemantics,
    concerns: &[("fsl_eval::probabilistic", &["fsl_eval::probabilistic"])],
    planned: false,
}];

const fn shared(row: &'static str, item: &'static str) -> Entry {
    Entry {
        row,
        rule: Rule::SharedSemantics,
        item,
        takes: "",
    }
}

#[trace("FR-1051-AC-4")]
#[test]
fn the_index_keeps_field_visibility_trait_arguments_associated_types_and_shadowed_methods() {
    let fixture = Fixture::new();
    fixture.checker(
        "pub struct Subject {
    pub open: u32,
    hidden: u32,
    pub(crate) wide: u32,
}
impl From<fsl_eval::simulation::model::ModelSystem> for Subject {
    fn from(_: fsl_eval::simulation::model::ModelSystem) -> Self { loop {} }
}
impl Subject {
    pub fn same(&self) {}
}
pub trait Named {
    fn same(&self);
}
impl Named for Subject {
    fn same(&self) {}
}
impl std::ops::Deref for Subject {
    type Target = fsl_eval::simulation::model::ModelSystem;
    fn deref(&self) -> &Self::Target { loop {} }
}
",
    );
    let index = Index::load(fixture.0.path(), |_| true).unwrap();
    let subject = index
        .types
        .iter()
        .find(|record| record.item.path == "fsl_replay::certificate::Subject")
        .unwrap();

    let visibility: Vec<(&str, &str)> = subject
        .fields
        .iter()
        .map(|field| {
            let kind = match field.visibility {
                syn::Visibility::Public(_) => "public",
                syn::Visibility::Restricted(_) => "restricted",
                syn::Visibility::Inherited => "private",
            };
            (field.name.as_str(), kind)
        })
        .collect();
    assert_eq!(
        visibility,
        [
            ("open", "public"),
            ("hidden", "private"),
            ("wide", "restricted")
        ]
    );

    let traits: Vec<String> = subject
        .trait_impls
        .iter()
        .map(|record| {
            let last = record.path.segments.last().unwrap();
            let arguments = match &last.arguments {
                syn::PathArguments::AngleBracketed(arguments) => arguments.args.len(),
                _ => 0,
            };
            format!("{}<{arguments}>", last.ident)
        })
        .collect();
    assert_eq!(traits, ["From<1>", "Named<0>", "Deref<0>"]);

    let deref = &subject.trait_impls[2];
    assert_eq!(deref.types.len(), 1);
    assert_eq!(deref.types[0].0, "Target");

    // `Named::same` is shadowed by the inherent `same` for path lookup, yet
    // the trait impl lists it.
    let shadowed = &subject.trait_impls[1];
    assert_eq!(shadowed.methods.len(), 1);
    let path = "fsl_replay::certificate::Subject::same";
    assert_eq!(shadowed_path(&index, shadowed.methods[0]), path);
    assert_eq!(
        index
            .values
            .iter()
            .filter(|value| value.item.path == path)
            .count(),
        2
    );
}

fn shadowed_path(index: &Index, value: usize) -> &str {
    &index.values[value].item.path
}

const SUBJECT_ROUTES: &[&str] = &["R-1"];
const SUBJECTS: &[Subject] = &[Subject {
    item: "fsl_replay::certificate::Subject",
    constructors: &[("fsl_replay::certificate::Subject::new", &["R-1"])],
}];
const SUBJECT_POLICY: Policy = Policy {
    routes: SUBJECT_ROUTES,
    subjects: SUBJECTS,
    ..BARE
};

/// A checker subject whose only holder of a `ModelSystem` is private, with
/// `extra` appended.
fn subject_source(field: &str, extra: &str) -> String {
    format!(
        "use fsl_eval::simulation::model::ModelSystem;
pub struct Subject {{
    {field}model: ModelSystem,
}}
impl Subject {{
    pub fn new() -> Subject {{ loop {{}} }}
    pub fn check(&self, count: u32) -> u32 {{ count }}
}}
{extra}
"
    )
}

fn any_line(lines: &[String], part: &str) -> bool {
    lines.iter().any(|line| line.contains(part))
}

#[trace("FR-1051-AC-4", "FR-1051-AC-10")]
#[test]
fn a_clean_checker_subject_passes_and_producer_code_may_name_its_constructor() {
    let fixture = Fixture::new();
    fixture.checker(&subject_source("", ""));
    fixture.analyze(
        "pub fn f() {
    fsl_replay::certificate::Subject::new();
    fsl_replay::certificate::Subject::check;
}
",
    );
    let outcome = fixture.run(&SUBJECT_POLICY);
    assert!(outcome.passed(), "{}", outcome.report());
}

#[trace("FR-1051-AC-4")]
#[test]
fn each_guard_of_a_checker_subject_fails_naming_the_subject_and_the_cause() {
    let cases: [(&str, String, &str); 8] = [
        (
            "a public holding field",
            subject_source("pub ", ""),
            "field model is visible outside its module",
        ),
        (
            "a crate-wide holding field",
            subject_source("pub(crate) ", ""),
            "field model is visible outside its module",
        ),
        (
            "a second constructor not in the data",
            subject_source("", "impl Subject { pub fn other() -> Subject { loop {} } }"),
            "fsl_replay::certificate::Subject::other returns the subject and is not a subject constructor",
        ),
        (
            "a method returning the producer-built value",
            subject_source("", "impl Subject { pub fn leak(&self) -> &ModelSystem { &self.model } }"),
            "fsl_replay::certificate::Subject::leak takes or returns producer-built ModelSystem",
        ),
        (
            "a method taking the producer-built value",
            subject_source("", "impl Subject { pub fn feed(&self, input: &ModelSystem) {} }"),
            "fsl_replay::certificate::Subject::feed takes or returns producer-built ModelSystem through input",
        ),
        (
            "a From impl over the producer-built value",
            subject_source("", "impl From<ModelSystem> for Subject { fn from(_: ModelSystem) -> Self { loop {} } }"),
            "impl From carries producer-built ModelSystem",
        ),
        (
            "an AsRef impl over the producer-built value",
            subject_source("", "impl AsRef<ModelSystem> for Subject { fn as_ref(&self) -> &ModelSystem { &self.model } }"),
            "impl AsRef carries producer-built ModelSystem",
        ),
        (
            "a Deref impl whose target is the producer-built value",
            subject_source("", "impl std::ops::Deref for Subject { type Target = ModelSystem; fn deref(&self) -> &ModelSystem { &self.model } }"),
            "impl Deref carries producer-built ModelSystem through Deref::Target",
        ),
    ];
    for (name, source, expected) in cases {
        let fixture = Fixture::new();
        fixture.checker(&source);
        let outcome = fixture.run(&SUBJECT_POLICY);
        assert!(
            any_line(&outcome.findings, expected)
                && any_line(
                    &outcome.findings,
                    "checker subject fsl_replay::certificate::Subject"
                ),
            "{name}: {}",
            outcome.report()
        );
    }
}

/// A free-function subject constructor is held to guard (iii) as a method
/// is: its return type may carry the subject, never a producer-built value
/// beside it.
#[trace("FR-1051-AC-4")]
#[test]
fn a_free_subject_constructor_returning_a_producer_built_value_fails() {
    const FREE: &[Subject] = &[Subject {
        item: "fsl_replay::certificate::Subject",
        constructors: &[
            ("fsl_replay::certificate::Subject::new", &["R-1"]),
            ("fsl_replay::certificate::build", &["R-1"]),
        ],
    }];
    let policy = Policy {
        routes: SUBJECT_ROUTES,
        subjects: FREE,
        ..BARE
    };
    let clean = Fixture::new();
    clean.checker(&subject_source(
        "",
        "pub fn build() -> Result<Subject, u32> { loop {} }",
    ));
    let outcome = clean.run(&policy);
    assert!(outcome.passed(), "{}", outcome.report());

    let leaking = Fixture::new();
    leaking.checker(&subject_source(
        "",
        "pub fn build() -> Result<Subject, ModelSystem> { loop {} }",
    ));
    let outcome = leaking.run(&policy);
    assert!(
        any_line(
            &outcome.findings,
            "checker subject fsl_replay::certificate::Subject: fsl_replay::certificate::build takes or returns producer-built ModelSystem through the return type"
        ),
        "{}",
        outcome.report()
    );
}

#[trace("FR-1051-AC-8", "FR-1051-AC-10")]
#[test]
fn wrong_subject_data_is_named() {
    const MISSING: &[Subject] = &[Subject {
        item: "fsl_replay::certificate::Subject",
        constructors: &[
            ("fsl_replay::certificate::Subject::gone", &["R-1"]),
            ("fsl_replay::certificate::Subject::check", &["R-9"]),
        ],
    }];
    let fixture = Fixture::new();
    fixture.checker(&subject_source("", ""));
    let outcome = fixture.run(&Policy {
        routes: SUBJECT_ROUTES,
        subjects: MISSING,
        ..BARE
    });
    assert!(any_line(
        &outcome.errors,
        "subject constructor fsl_replay::certificate::Subject::gone: the item does not exist"
    ));
    assert!(any_line(
        &outcome.errors,
        "subject constructor fsl_replay::certificate::Subject::check: does not return Subject"
    ));
    assert!(any_line(
        &outcome.errors,
        "subject constructor fsl_replay::certificate::Subject::check: no route R-9 in FR-1051"
    ));
}

const AUTOMATON: &str = "pub mod simulation {
    pub mod model { pub struct ModelSystem; }
}
pub mod automaton {
    pub struct Key;
    pub fn translate() {}
    pub struct Monitor;
    impl Monitor {
        pub fn new() {}
        pub fn other() {}
    }
}
";

const S_1: &[ExceptionRow] = &[ExceptionRow {
    id: "S-1",
    rule: Rule::SharedSemantics,
    concerns: &[("fsl_eval::automaton", &["fsl_eval::automaton"])],
    planned: false,
}];

const S_1_KEY: Entry = shared("S-1", "fsl_eval::automaton::Key");
const S_1_MONITOR: Entry = shared("S-1", "fsl_eval::automaton::Monitor");
const S_1_TRANSLATE: Entry = shared("S-1", "fsl_eval::automaton::translate");
const S_1_NEW: Entry = shared("S-1", "fsl_eval::automaton::Monitor::new");
const S_1_OTHER: Entry = shared("S-1", "fsl_eval::automaton::Monitor::other");

const S_1_RULE: &[NamedFrom] = &[NamedFrom {
    row: "S-1",
    files: &["probability_certificate.rs", "probability_certificate/**"],
    allowed: &[("fsl_eval::automaton::Monitor::new", "QSL-3654")],
}];

const NONE_ALLOWED: &[NamedFrom] = &[NamedFrom {
    allowed: &[],
    ..S_1_RULE[0]
}];

fn s_1_fixture(checker: &str, producer: &str) -> Fixture {
    let fixture = Fixture::new();
    fixture
        .write("fsl-eval/src/lib.rs", AUTOMATON)
        .write(
            "fsl-replay/src/lib.rs",
            "pub mod probability_certificate;\n",
        )
        .write("fsl-replay/src/probability_certificate.rs", checker);
    fixture.analyze(producer);
    fixture
}

#[trace("FR-1051-AC-6", "FR-1051-AC-7")]
#[test]
fn split_replay_roots_check_each_file_and_govern_checker_calls_at_their_own_site() {
    let fixture = s_1_fixture("", "pub fn p() { fsl_eval::automaton::translate(); }");
    fixture.write(
        "Cargo.toml",
        r#"[workspace]
members = ["fsl-foundation", "fsl-eval", "fsl-replay", "fsl-replay-base", "fsl-analyze"]
resolver = "2"
"#,
    );
    fixture.package("fsl-replay-base", "fsl-eval = { path = \"../fsl-eval\" }\n");
    fixture
        .write(
            "fsl-replay-base/src/lib.rs",
            "pub mod probability_certificate;\n",
        )
        .write("fsl-replay-base/src/probability_certificate.rs", "");
    let classes = Classes {
        by_file: &["fsl-replay", "fsl-replay-base"],
        ..BARE.classes
    };
    let policy = Policy { classes, ..BARE };
    let clean = fixture.run(&policy);
    assert!(clean.passed(), "{}", clean.report());

    fixture
        .write(
            "fsl-replay-base/src/lib.rs",
            "pub mod probability_certificate; mod unknown;\n",
        )
        .write("fsl-replay-base/src/unknown.rs", "")
        .write(
            "fsl-replay-base/src/probability_certificate.rs",
            "pub fn check() { fsl_eval::automaton::translate(); }\n",
        );
    let outcome = fixture.run(&Policy {
        exceptions: S_1,
        entries: &[S_1_TRANSLATE],
        named_from: NONE_ALLOWED,
        ..policy
    });
    assert_eq!(
        outcome.errors,
        ["file fsl-replay-base/src/unknown.rs is in no class"]
    );
    assert!(
        has(
            &outcome.findings,
            "checker code names fsl_eval::automaton::translate, recorded under S-1, from \
         probability_certificate.rs, probability_certificate/**: \
         fsl-replay-base/src/probability_certificate.rs:1"
        ),
        "{}",
        outcome.report()
    );
}

#[trace("FR-1051-AC-9")]
#[test]
fn each_file_classified_source_root_must_appear_in_the_requirement() {
    let policy = Policy {
        classes: Classes {
            by_file: &["fsl-replay", "second-replay"],
            ..BARE.classes
        },
        ..BARE
    };
    let differences = spec::differences(&read(REQUIREMENT), &policy);
    assert!(has(
        &differences,
        "class \"Producer code\": the data has second-replay/src, FR-1051 does not"
    ));
}

#[trace("FR-1051-AC-7")]
#[test]
fn checker_code_in_the_probability_certificate_names_only_the_allowed_s_1_functions() {
    let policy = Policy {
        exceptions: S_1,
        entries: &[],
        named_from: S_1_RULE,
        ..BARE
    };
    let producer = "pub fn p() {
    fsl_eval::automaton::translate();
    fsl_eval::automaton::Monitor::new();
    fsl_eval::automaton::Monitor::other();
}
";

    // The allowed function, and an S-1 type, pass.
    let allowed = s_1_fixture(
        "pub fn f() {\n    fsl_eval::automaton::Monitor::new();\n    let _ = fsl_eval::automaton::Key;\n}\n",
        producer,
    );
    let outcome = allowed.run(&Policy {
        entries: &[S_1_KEY, S_1_MONITOR, S_1_NEW],
        ..policy
    });
    assert!(outcome.passed(), "{}", outcome.report());

    // A recorded function that is not on the allow-list fails, naming the
    // item and the site.
    let translate = s_1_fixture(
        "pub fn f() {\n    fsl_eval::automaton::translate();\n}\n",
        producer,
    );
    let outcome = translate.run(&Policy {
        entries: &[S_1_TRANSLATE],
        named_from: NONE_ALLOWED,
        ..policy
    });
    assert!(
        has(
            &outcome.findings,
            "checker code names fsl_eval::automaton::translate, recorded under S-1, from \
             probability_certificate.rs, probability_certificate/**: \
             fsl-replay/src/probability_certificate.rs:2"
        ),
        "{}",
        outcome.report()
    );

    // A fifth function (not the allowed one) fails even with the allowed
    // one named.
    let other = s_1_fixture(
        "pub fn f() {\n    fsl_eval::automaton::Monitor::new();\n    fsl_eval::automaton::Monitor::other();\n}\n",
        producer,
    );
    let outcome = other.run(&Policy {
        entries: &[S_1_MONITOR, S_1_NEW, S_1_OTHER],
        ..policy
    });
    assert_eq!(outcome.findings.len(), 1, "{}", outcome.report());
    assert!(any_line(
        &outcome.findings,
        "names fsl_eval::automaton::Monitor::other, recorded under S-1"
    ));

    // An allowed item that checker code no longer names is stale.
    let none = s_1_fixture("pub fn f() {}\n", "pub fn p() {}\n");
    let outcome = none.run(&Policy {
        entries: &[S_1_NEW],
        ..policy
    });
    assert!(any_line(
        &outcome.errors,
        "row S-1 allowed item fsl_eval::automaton::Monitor::new (QSL-3654): no longer named from"
    ));
}

#[trace("FR-1051-AC-7", "FR-1051-AC-23")]
#[test]
fn an_entry_covers_its_finding_and_a_stale_entry_fails() {
    const ONE: &[Entry] = &[shared("S-3", "fsl_eval::probabilistic::step")];
    let policy = Policy {
        exceptions: SHARED_ROWS,
        entries: ONE,
        ..BARE
    };
    let fixture = Fixture::new();
    fixture.checker(
        "pub fn f() {\n    fsl_eval::probabilistic::step();\n    fsl_eval::probabilistic::step();\n}\n",
    );
    let covered = fixture.run(&policy);
    assert!(covered.passed(), "{}", covered.report());
    assert_eq!(covered.recorded, 1);

    fixture.checker("pub fn f() {\n    fsl_eval::value::model_value();\n}\n");
    let outcome = fixture.run(&policy);
    assert_eq!(
        outcome.findings,
        [
            "checker code names fsl_eval::value::model_value outside the trusted base: \
             fsl-replay/src/certificate.rs:2"
        ]
    );
    assert_eq!(
        outcome.errors,
        ["stale entry: row S-3 fsl_eval::probabilistic::step  matches no finding"]
    );
}

#[trace("FR-1051-AC-7", "FR-1051-AC-10")]
#[test]
fn every_work_scope_checker_function_is_recorded() {
    let outcome = check(repository(), &data::FSL).unwrap();
    let blind: Vec<&String> = outcome
        .findings
        .iter()
        .chain(&outcome.errors)
        .filter(|line| line.contains("_with_work_scope"))
        .collect();
    assert_eq!(blind, Vec::<&String>::new());
}

#[trace("FR-1051-AC-8")]
#[test]
fn wrong_data_is_named() {
    const WRONG: &[Entry] = &[
        shared("S-3", "fsl_eval::probabilistic::gone"),
        shared("S-3", "fsl_eval::value::model_value"),
        shared("S-99", "fsl_eval::probabilistic::step"),
        Entry {
            row: "S-3",
            rule: Rule::ProducerCall,
            item: "fsl_eval::probabilistic::step",
            takes: "",
        },
        shared("S-14", "fsl_eval::planned::item"),
        Entry {
            row: "O-1",
            rule: Rule::ProducerObject,
            item: "fsl_eval::probabilistic::step",
            takes: "ModelSystem",
        },
    ];
    const ROWS: &[ExceptionRow] = &[
        ExceptionRow {
            id: "S-3",
            rule: Rule::SharedSemantics,
            concerns: &[("fsl_eval::probabilistic", &["fsl_eval::probabilistic"])],
            planned: false,
        },
        ExceptionRow {
            id: "S-4",
            rule: Rule::SharedSemantics,
            concerns: &[],
            planned: false,
        },
        ExceptionRow {
            id: "S-14",
            rule: Rule::SharedSemantics,
            concerns: &[],
            planned: true,
        },
        ExceptionRow {
            id: "O-1",
            rule: Rule::ProducerObject,
            concerns: &[("fsl_eval::value", &["fsl_eval::value"])],
            planned: false,
        },
    ];
    const DATA_ONLY: &[BaseRow] = &[BaseRow {
        id: "B-10",
        modules: &["fsl-eval"],
        prefix: "",
        extent: Extent::DataItems,
        except: &[],
        recorded: &["fsl_eval::probabilistic::step"],
        type_items: &[],
    }];
    let fixture = Fixture::new();
    let outcome = fixture.run(&Policy {
        base: DATA_ONLY,
        exceptions: ROWS,
        routes: &["R-1"],
        check_entries: &[("fsl_replay::missing", &["R-9"])],
        codec: &[("fsl_eval::probabilistic::step", "C-9")],
        entries: WRONG,
        ..BARE
    });
    for expected in [
        "entry S-3 fsl_eval::probabilistic::gone: the item does not exist",
        "entry S-3 fsl_eval::value::model_value: the item is defined outside the modules row S-3 \
         concerns",
        "entry S-99 fsl_eval::probabilistic::step: no row S-99 in FR-1051",
        "entry S-3 fsl_eval::probabilistic::step: breaks \"Producer call into checker\", but row \
         S-3 is \"Shared semantics\"",
        "row S-4 has no entry",
        "entry O-1 fsl_eval::probabilistic::step: the item is defined outside the modules row O-1 \
         concerns",
        "check entry fsl_replay::missing: the item does not exist",
        "check entry fsl_replay::missing: no route R-9 in FR-1051",
        "codec function fsl_eval::probabilistic::step: no codec class C-9 in FR-1051",
        "B-10 item fsl_eval::probabilistic::step: is a function, not data",
    ] {
        assert!(
            has(&outcome.errors, expected),
            "{expected}\n{}",
            outcome.report()
        );
    }
    assert!(
        !outcome
            .errors
            .iter()
            .any(|error| error.contains("fsl_eval::planned::item")),
        "a planned row's entry is exempt: {}",
        outcome.report()
    );
}

#[trace("FR-1051-AC-10")]
#[test]
fn routes_and_check_entries_cover_each_other() {
    let fixture = Fixture::new();
    fixture.checker(DOCUMENT);
    let outcome = fixture.run(&Policy {
        routes: &["R-1", "R-2"],
        check_entries: &[
            (
                "fsl_replay::certificate::check_probability_certificate_document",
                &["R-1"],
            ),
            ("fsl_replay::certificate::derive_rank", &[]),
        ],
        ..BARE
    });
    assert_eq!(
        outcome.errors,
        [
            "check entry fsl_replay::certificate::derive_rank: names no route",
            "route R-2 has no check entry",
        ]
    );
}

#[trace("FR-1051-AC-10")]
#[test]
fn settling_code_naming_an_undeclared_checker_function_fails() {
    let fixture = Fixture::new();
    fixture
        .checker(DOCUMENT)
        .write(
            "fsl-replay/src/lib.rs",
            "pub mod certificate;\npub mod proof_result;\n",
        )
        .write(
            "fsl-replay/src/proof_result.rs",
            "pub fn settle() {\n    crate::certificate::derive_rank();\n}\n",
        );
    let outcome = fixture.run(&DOCUMENT_POLICY);
    assert_eq!(
        outcome.findings,
        [
            "settling code names checker item fsl_replay::certificate::derive_rank, neither a \
             check entry nor a codec function: fsl-replay/src/proof_result.rs:2"
        ]
    );

    const ROWS: &[ExceptionRow] = &[ExceptionRow {
        id: "P-1",
        rule: Rule::ProducerCall,
        concerns: &[("certificate.rs", &["fsl-replay/src/certificate.rs"])],
        planned: false,
    }];
    const RECORDED: &[Entry] = &[Entry {
        row: "P-1",
        rule: Rule::ProducerCall,
        item: "fsl_replay::certificate::derive_rank",
        takes: "",
    }];
    let outcome = fixture.run(&Policy {
        exceptions: ROWS,
        entries: RECORDED,
        ..DOCUMENT_POLICY
    });
    assert!(outcome.passed(), "{}", outcome.report());
    assert_eq!(outcome.recorded, 1);
}

fn repository() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn read(relative: &str) -> String {
    fs::read_to_string(repository().join(relative)).unwrap()
}

const REQUIREMENT: &str =
    "spec/functional/FR-1051-keep-each-certificate-checker-on-a-declared-trusted-base.md";

#[trace("FR-1051-AC-7", "FR-1051-AC-8", "FR-1051-AC-10")]
#[trace("FR-1051-AC-20", "FR-1051-AC-22")]
#[test]
fn the_repository_passes_with_its_recorded_sharings() {
    let outcome = check(repository(), &data::FSL).unwrap();
    assert!(outcome.passed(), "{}", outcome.report());
}

/// Failing first on 48d7e6c6, where the closure checker names `ZeroProgress`,
/// replay names the producer's identity and undefined-finding functions and
/// the zone producers name `Zone::from_matrix` and `Zone::zero`: with the
/// recorded rows S-10, S-13, S-14 and P-13 taken out, the check reports no
/// sharing of those items.
#[trace("FR-1051-AC-2", "FR-1051-AC-3", "FR-1051-AC-10")]
#[test]
fn the_removed_rows_leave_no_sharing_of_their_items() {
    const REMOVED: [&str; 4] = ["S-10", "S-13", "S-14", "P-13"];
    let exceptions: Vec<ExceptionRow> = data::FSL
        .exceptions
        .iter()
        .filter(|row| !REMOVED.contains(&row.id))
        .copied()
        .collect();
    let entries: Vec<Entry> = data::FSL
        .entries
        .iter()
        .filter(|entry| !REMOVED.contains(&entry.row))
        .copied()
        .collect();
    let policy = Policy {
        exceptions: Box::leak(exceptions.into_boxed_slice()),
        entries: Box::leak(entries.into_boxed_slice()),
        ..data::FSL
    };
    let report = check(repository(), &policy).unwrap().report();
    for item in [
        "fsl_eval::simulation::progress::ZeroProgress",
        "counterexample::undefined_finding",
        "ClauseIdentity::of_admitted",
        "HyperIdentity::resolve",
        "StateGraphIdentity::resolve",
        "zone::Zone::from_matrix",
        "zone::Zone::zero",
    ] {
        assert!(!report.contains(item), "{item} is still shared:\n{report}");
    }
}

/// Failing first on d60ed805, where replay's graph checker names the producer's
/// `explore_digital_state_graph` and `DigitalStateGraph` (S-11), the root
/// re-exports `same_source_transition` and the native-result reader calls
/// `task_product::source_transition` (P-9): with rows S-11 and P-9 taken out,
/// the check reports no sharing of those items.
#[trace("FR-1051-AC-2", "FR-1051-AC-3", "FR-1051-AC-10")]
#[test]
fn rows_s_11_and_p_9_leave_no_sharing_of_their_items() {
    const REMOVED: [&str; 2] = ["S-11", "P-9"];
    let exceptions: Vec<ExceptionRow> = data::FSL
        .exceptions
        .iter()
        .filter(|row| !REMOVED.contains(&row.id))
        .copied()
        .collect();
    let entries: Vec<Entry> = data::FSL
        .entries
        .iter()
        .filter(|entry| !REMOVED.contains(&entry.row))
        .copied()
        .collect();
    let policy = Policy {
        exceptions: Box::leak(exceptions.into_boxed_slice()),
        entries: Box::leak(entries.into_boxed_slice()),
        ..data::FSL
    };
    let report = check(repository(), &policy).unwrap().report();
    for item in [
        "digital_state_graph::DigitalStateGraph",
        "digital_state_graph::explore_digital_state_graph",
        "wire::same_source_transition",
        "wire::source_transition",
    ] {
        assert!(!report.contains(item), "{item} is still shared:\n{report}");
    }
}

/// QSL-4067 S-9 step 1: the S-9 entries for `ProtocolClass` and
/// `protocol_constraints` are gone, and the check reports no sharing of either:
/// the checker derives the classes and the constraints itself.
#[trace("FR-1051-AC-2", "FR-1051-AC-3", "FR-1051-AC-10")]
#[test]
fn the_s_9_class_and_constraint_entries_leave_no_sharing() {
    const REMOVED: [&str; 2] = [
        "fsl_eval::simulation::protocol::fairness::ProtocolClass",
        "fsl_eval::simulation::protocol::fairness::protocol_constraints",
    ];
    assert!(
        data::FSL
            .entries
            .iter()
            .all(|entry| !REMOVED.contains(&entry.item)),
        "the recorded entries still name a removed item"
    );
    let report = check(repository(), &data::FSL).unwrap().report();
    for item in [
        "protocol::fairness::ProtocolClass",
        "protocol::fairness::protocol_constraints",
    ] {
        assert!(!report.contains(item), "{item} is still shared:\n{report}");
    }
}

/// QSL-4067 S-9 steps 1 and 2: the lint counts names, not method calls or the
/// B-7 wrappers that delegate into `fairness.rs`, so this reads the checker
/// files for those calls. No checker file derives a class or a fairness set
/// through the producer.
#[trace("FR-1051-AC-2", "FR-1051-AC-3")]
#[test]
fn no_checker_file_derives_protocol_fairness_through_the_producer() {
    fn files(directory: &Path, found: &mut Vec<std::path::PathBuf>) {
        for entry in fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            if path.is_dir() {
                if name != "tests" {
                    files(&path, found);
                }
            } else if name.ends_with(".rs")
                && !name.ends_with("tests.rs")
                && !name.ends_with("_fixture.rs")
            {
                found.push(path);
            }
        }
    }
    let mut checker = Vec::new();
    let classes = &data::FSL.classes;
    for root in classes.by_file {
        let source = repository().join(root).join("src");
        let mut paths = Vec::new();
        files(&source, &mut paths);
        // The split engine contains producer-only fairness implementations.
        // Keep scanning mixed files, including all checker overrides.
        checker.extend(paths.into_iter().filter(|path| {
            let file = path
                .strip_prefix(&source)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            !classes
                .producer_files
                .iter()
                .any(|pattern| super::matches_file(pattern, &file))
                || classes.checker_items.iter().any(|(at, _)| *at == file)
        }));
    }
    const CALLS: [&str; 11] = [
        "::class_of(",
        "::clause_constraints(",
        "::fairness_set(",
        "::fairness_set_with_targets(",
        "::package_fairness_set(",
        ".class_of(",
        ".clause_constraints(",
        "visibility_constraints(",
        ".fairness_set(",
        ".fairness_set_with_targets(",
        "package_fairness_set(",
    ];
    let mut found = Vec::new();
    for path in &checker {
        let Ok(text) = fs::read_to_string(path) else {
            continue;
        };
        let text = text.split("#[cfg(test)]").next().unwrap_or_default();
        for call in CALLS {
            for (number, line) in text.lines().enumerate() {
                let code = line.split("//").next().unwrap_or_default();
                let model_route = code.contains("SubjectSystem::clause_constraints(");
                if code.contains(call) && !model_route {
                    found.push(format!("{}:{}: {call}", path.display(), number + 1));
                }
            }
        }
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

#[trace("FR-1051-AC-9")]
#[trace("FR-1051-AC-20", "FR-1051-AC-22")]
#[test]
fn the_requirement_and_the_data_agree() {
    assert_eq!(
        spec::differences(&read(REQUIREMENT), &data::FSL),
        Vec::<String>::new()
    );
}

#[trace("FR-1051-AC-9")]
#[test]
fn exact_kernel_and_profile_grants_detect_substitutions() {
    let requirement = read(REQUIREMENT);
    for (item, subject) in [
        ("fsl_eval_kernel::timed::PlaceConstraint::new", "B-14 kernel data constructors"),
        ("fsl_replay_engine::source_finite_subject::profile_reads", "B-16 temporal profile vocabulary"),
    ] {
        let changed = requirement.replace(item, "producer::derive");
        let differences = spec::differences(&changed, &data::FSL);
        assert!(has(&differences, &format!("{subject}: FR-1051 has producer::derive, the data does not")));
        assert!(has(&differences, &format!("{subject}: the data has {item}, FR-1051 does not")));
    }
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_route_owner_in_the_wrong_crate_is_named() {
    let original = "fsl_replay_certificate_check::model_check::replay::settle";
    let changed =
        read(REQUIREMENT).replace(original, "fsl_replay_engine::model_check::replay::settle");
    let differences = spec::differences(&changed, &data::FSL);
    assert!(has(&differences, "route rule owner: FR-1051 has model-trace:fsl_replay_engine::model_check::replay::settle, the data does not"));
    assert!(has(&differences, "route rule owner: the data has model-trace:fsl_replay_certificate_check::model_check::replay::settle, FR-1051 does not"));
}

#[trace("FR-1051-AC-9", "FR-1051-AC-20")]
#[test]
fn a_route_owner_must_be_unique() {
    let requirement = read(REQUIREMENT);
    let row = requirement
        .lines()
        .find(|line| line.trim_start().starts_with("| model-trace |"))
        .unwrap();
    let owner = "`fsl_replay_certificate_check::model_check::replay::settle`";
    for replacement in [
        String::new(),
        format!("{owner}, `z_producer::settle`"),
        format!("{owner}, {owner}"),
    ] {
        let changed = requirement.replace(row, &row.replace(owner, &replacement));
        let differences = spec::differences(&changed, &data::FSL);
        assert!(has(&differences, "route rule model-trace: expected exactly one owner"));
    }
    let duplicate = requirement.replace(row, &format!("{row}\n{row}"));
    let differences = spec::differences(&duplicate, &data::FSL);
    assert!(has(&differences, "route rule model-trace: duplicate owner row"));
}

#[trace("FR-1051-AC-9")]
#[test]
fn checked_settlement_entries_match_the_requirement_and_detect_omissions() {
    let requirement = read(REQUIREMENT);
    assert_eq!(
        spec::settlement_entry_differences(&requirement, &data::FSL),
        Vec::<String>::new()
    );
    let missing_spec_entry = requirement.replace(
        "`fsl_replay_planner::planner::transfer::settle_transfer`",
        "",
    );
    assert!(
        spec::settlement_entry_differences(&missing_spec_entry, &data::FSL)
            .iter()
            .any(|difference| difference.contains("settle_transfer"))
    );
    let missing_data_entry = Policy {
        settlement_entries: &[],
        ..data::FSL
    };
    assert!(
        spec::settlement_entry_differences(&requirement, &missing_data_entry)
            .iter()
            .any(|difference| difference.contains("settle_transfer"))
    );
}

#[trace("FR-1051-AC-9", "FR-1051-AC-41")]
#[test]
fn replay_decision_types_match_the_requirement_and_detect_omissions() {
    let requirement = read(REQUIREMENT);
    assert!(spec::replay_decision_type_differences(&requirement, &data::FSL).is_empty());
    for name in data::FSL.replay_decision_types {
        let omitted = requirement.replace(&format!("| `{name}` |"), "");
        assert!(spec::replay_decision_type_differences(&omitted, &data::FSL)
            .iter()
            .any(|difference| difference.contains(name)));
    }
    let missing = Policy {
        replay_decision_types: &[],
        ..data::FSL
    };
    assert!(!spec::replay_decision_type_differences(&requirement, &missing).is_empty());
}

#[trace("FR-1051-AC-9")]
#[test]
fn plan_certificate_base_items_match_the_requirement() {
    let plan_evaluator = data::FSL
        .base
        .iter()
        .find(|row| row.id == "B-13")
        .expect("B-13 plan-certificate row is present");
    assert_eq!(plan_evaluator.type_items.len(), 8);
    assert_eq!(plan_evaluator.recorded.len(), 30);
    assert!(plan_evaluator
        .recorded
        .contains(&"fsl_eval::automaton::policy::StepPolicy::copy_states"));
    let all_items = plan_evaluator
        .type_items
        .iter()
        .chain(plan_evaluator.recorded.iter())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(all_items.len(), 38);
    assert!(all_items.contains(
        &"fsl_eval::simulation::model::timed::weighted_plan_regions::native_weighted_draw_regions"
    ));
    assert!(!all_items.iter().any(|item| item.contains("read_clocked_word")
        || item.contains("with_each_activation_atom")
        || item.contains("elapsed_objective_increases")
        || item.contains("plan_time_boundaries")
        || item.contains("partition_goal_comparisons")
        || item.ends_with("::weighted_plan_regions")
        || item.ends_with("::collect_supports")));

    let differences = spec::differences(&read(REQUIREMENT), &data::FSL)
        .into_iter()
        .filter(|difference| {
            difference.starts_with("B-12 native interface type items")
                || difference.starts_with("B-13 plan certificate evaluator type items")
                || difference.starts_with("B-13 plan certificate evaluator function items")
        })
        .collect::<Vec<_>>();
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_changed_native_query_type_extent_is_named() {
    let changed = read(REQUIREMENT).replace(
        "- `fsl_eval::smt::query::SmtItem`",
        "- `fsl_eval::smt::script::Term`",
    );
    let differences = spec::differences(&changed, &data::FSL);
    assert!(has(
        &differences,
        "B-12 native interface type items: FR-1051 has fsl_eval::smt::script::Term, the data does not"
    ));
    assert!(has(&differences,
        "B-12 native interface type items: the data has fsl_eval::smt::query::SmtItem, FR-1051 does not"));
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_changed_native_measure_type_extent_is_named() {
    let changed = read(REQUIREMENT).replace(
        "- `fsl_eval_kernel::probabilistic::MeasurePlan`",
        "- `fsl_eval_kernel::probabilistic::UndeclaredMeasure`",
    );
    let differences = spec::differences(&changed, &data::FSL);
    assert!(has(&differences,
        "B-12 native interface type items: FR-1051 has fsl_eval_kernel::probabilistic::UndeclaredMeasure, the data does not"));
    assert!(has(&differences,
        "B-12 native interface type items: the data has fsl_eval_kernel::probabilistic::MeasurePlan, FR-1051 does not"));
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_changed_native_value_type_extent_is_named() {
    let changed = read(REQUIREMENT).replace(
        "- `fsl_eval::value::collections::Spec`",
        "- `fsl_eval::value::collections::UndeclaredState`",
    );
    let differences = spec::differences(&changed, &data::FSL);
    assert!(has(&differences,
        "B-12 native interface type items: FR-1051 has fsl_eval::value::collections::UndeclaredState, the data does not"));
    assert!(has(&differences,
        "B-12 native interface type items: the data has fsl_eval::value::collections::Spec, FR-1051 does not"));
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_changed_native_hybrid_certificate_type_extent_is_named() {
    let changed = read(REQUIREMENT).replace(
        "- `fsl_replay_certificate_check::hybrid_replay::certificate::wire::Body`",
        "- `fsl_replay_certificate_check::hybrid_replay::certificate::wire::UndeclaredBody`",
    );
    let differences = spec::differences(&changed, &data::FSL);
    assert!(has(&differences,
        "B-12 native interface type items: FR-1051 has fsl_replay_certificate_check::hybrid_replay::certificate::wire::UndeclaredBody, the data does not"));
    assert!(has(&differences,
        "B-12 native interface type items: the data has fsl_replay_certificate_check::hybrid_replay::certificate::wire::Body, FR-1051 does not"));
}

#[trace("FR-1051-AC-3", "FR-1051-AC-8")]
#[test]
fn native_hybrid_certificate_data_does_not_admit_flowpipe_judgement() {
    const HYBRID_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &["fsl_replay::hybrid_replay::certificate::wire::Body"],
    }];
    let fixture = Fixture::new();
    fixture.write("fsl-replay/src/lib.rs", "pub mod hybrid_replay;");
    fixture.write(
        "fsl-replay/src/hybrid_replay.rs",
        "pub mod certificate { pub mod wire {
pub enum Body { Flowpipe }
impl Body { pub fn probe_flowpipe() {} }
} }",
    );
    fixture.analyze(
        "use fsl_replay::hybrid_replay::certificate::wire::Body;
pub fn probe() { Body::probe_flowpipe(); }",
    );
    let outcome = fixture.run(&Policy {
        base: HYBRID_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "producer code names checker item fsl_replay::hybrid_replay::certificate::wire::Body::probe_flowpipe, neither a check entry nor a codec function: fsl-analyze/src/lib.rs:2",
    ]);
}

#[trace("FR-1051-AC-1", "FR-1051-AC-8")]
#[test]
fn native_hyper_data_does_not_admit_product_or_key_derivation() {
    const HYPER_DATA: &[BaseRow] = &[BaseRow {
        id: "B-12",
        modules: &[],
        prefix: "fsl_replay::",
        extent: Extent::TypeItems,
        except: &[],
        recorded: &[],
        type_items: &[
            "fsl_eval::hyper::product::HyperState",
            "fsl_eval::hyper::product::HyperKey",
        ],
    }];
    let fixture = Fixture::new();
    fixture.write(
        "fsl-eval/src/lib.rs",
        "pub mod hyper { pub mod product {
pub struct HyperState; impl HyperState { pub fn new() {} }
pub struct HyperKey; impl HyperKey { pub fn of() {} pub fn encode_into() {} }
pub struct HyperProduct; impl HyperProduct { pub fn new() {} }
} }",
    );
    fixture.checker(
        "use fsl_eval::hyper::product::{HyperState, HyperKey};
pub fn probe() {
    HyperState::new();
    HyperKey::of();
    HyperKey::encode_into();
    fsl_eval::hyper::product::HyperProduct::new();
}",
    );
    let outcome = fixture.run(&Policy {
        base: HYPER_DATA,
        ..BARE
    });
    assert!(outcome.errors.is_empty(), "{}", outcome.report());
    assert_eq!(outcome.findings, [
        "checker code names fsl_eval::hyper::product::HyperKey::encode_into outside the trusted base: fsl-replay/src/certificate.rs:5",
        "checker code names fsl_eval::hyper::product::HyperKey::of outside the trusted base: fsl-replay/src/certificate.rs:4",
        "checker code names fsl_eval::hyper::product::HyperProduct outside the trusted base: fsl-replay/src/certificate.rs:6",
        "checker code names fsl_eval::hyper::product::HyperProduct::new outside the trusted base: fsl-replay/src/certificate.rs:6",
        "checker code names fsl_eval::hyper::product::HyperState::new outside the trusted base: fsl-replay/src/certificate.rs:3",
    ]);
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_changed_native_hyper_type_extent_is_named() {
    let changed = read(REQUIREMENT).replace(
        "- `fsl_eval::hyper::product::HyperState`",
        "- `fsl_eval::hyper::product::HyperProduct`",
    );
    let differences = spec::differences(&changed, &data::FSL);
    assert!(has(&differences,
        "B-12 native interface type items: FR-1051 has fsl_eval::hyper::product::HyperProduct, the data does not"));
    assert!(has(&differences,
        "B-12 native interface type items: the data has fsl_eval::hyper::product::HyperState, FR-1051 does not"));
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_changed_table_is_named() {
    let changed = read(REQUIREMENT)
        .replace(
            "`certificate/timed_explore.rs`",
            "`certificate/timed_search.rs`",
        )
        .replace("| module, except S-9 |", "| module |")
        .replace("| S-6 | Shared semantics |", "| S-6 | Producer object |")
        .replace("| R-63 |", "| R-99 |")
        .replace("`FiniteTracePopulation`", "`FiniteTrace`")
        .replace(
            "`num_integer`, `num_traits` | whole crate |",
            "`num_integer`, `num_traits` | type items |",
        )
        .replace(
            "`fsl_eval::model_subject` | module |",
            "`fsl_eval::model_reading` | module |",
        )
        .replace("| `product_action.rs` |", "| `product_actions.rs` |")
        .replace("| S-9 | Shared semantics |", "| S-99 | Shared semantics |");
    let differences = spec::differences(&changed, &data::FSL);
    for expected in [
        "class \"Checker code\": FR-1051 has certificate/timed_search.rs, the data does not",
        "class \"Checker code\": the data has certificate/timed_explore.rs, FR-1051 does not",
        "base row B-7 exceptions: the data has S-9, FR-1051 does not",
        "exception row S-6: rule \"Producer object\" is not the data's \"Shared semantics\"",
        "routes: FR-1051 has R-99, the data does not",
        "routes: the data has R-63, FR-1051 does not",
        "producer-built types: FR-1051 has FiniteTrace, the data does not",
        "producer-built types: the data has FiniteTracePopulation, FR-1051 does not",
        "base row B-4: extent \"type items\" is not the data's WholeCrate",
        "base row B-8: FR-1051 has fsl_eval::model_reading, the data does not",
        "base row B-8: the data has fsl_eval::model_subject, FR-1051 does not",
        "exception row S-12: FR-1051 has product_actions.rs, the data does not",
        "exception row S-12: the data has product_action.rs, FR-1051 does not",
        "exception row S-99: not in the data",
        "exception row S-9: not in FR-1051",
    ] {
        assert!(has(&differences, expected), "{expected}\n{differences:#?}");
    }
    assert_eq!(differences.len(), 15, "{differences:#?}");
}

#[trace("FR-1051-AC-9")]
#[test]
fn a_selector_wider_than_its_concern_is_named() {
    // S-4 was removed from FR-1051 (checker code owns the fairness derivation),
    // so the widened row is S-6, which FR-1051 still records.
    const WIDENED: &[ExceptionRow] = &[ExceptionRow {
        id: "S-6",
        rule: Rule::SharedSemantics,
        concerns: &[
            ("fsl_eval::temporal", &["fsl_eval"]),
            ("fsl_eval::value", &["fsl_eval::value"]),
        ],
        planned: false,
    }];
    let policy = Policy {
        exceptions: WIDENED,
        ..data::FSL
    };
    let differences = spec::differences(&read(REQUIREMENT), &policy);
    let expected =
        "exception row S-6: selector fsl_eval does not match the concern fsl_eval::temporal";
    assert!(has(&differences, expected), "{differences:#?}");
}

#[trace("FR-1051-AC-15")]
#[test]
fn ce_7_must_say_the_checker_shares_the_concrete_run_alone() {
    let named =
        Some("ADR-028 CE-7 does not limit what the checker shares to the concrete run alone");
    let silent = "| CE-7 | The checker is small. |\n";
    let shared_product = "| CE-7 | What the checker shares is the concrete run alone, and the \
                          product construction is shared with EN-1. |\n";
    let narrowed = "| CE-7 | What the checker shares is the concrete run alone. |\n";
    assert_eq!(spec::ce_7_difference(silent).as_deref(), named);
    assert_eq!(spec::ce_7_difference(shared_product).as_deref(), named);
    assert_eq!(spec::ce_7_difference("").as_deref(), named);
    assert_eq!(spec::ce_7_difference(narrowed), None);
    let adr = read("spec/decisions/ADR-028-exact-probabilistic-engine.md");
    assert_eq!(spec::ce_7_difference(&adr), None);
}

/// `Box<dyn Tr<inner>>`, built from a parsed template so that `inner` is
/// never printed or parsed.
fn boxed_trait_object(inner: syn::Type) -> syn::Type {
    let mut outer: syn::Type = syn::parse_quote!(Box<dyn Tr<X>>);
    if let syn::Type::Path(boxed) = &mut outer {
        if let syn::PathArguments::AngleBracketed(arguments) = &mut boxed.path.segments[0].arguments
        {
            if let Some(syn::GenericArgument::Type(syn::Type::TraitObject(object))) =
                arguments.args.first_mut()
            {
                if let Some(syn::TypeParamBound::Trait(bound)) = object.bounds.first_mut() {
                    if let syn::PathArguments::AngleBracketed(arguments) =
                        &mut bound.path.segments[0].arguments
                    {
                        arguments.args[0] = syn::GenericArgument::Type(inner);
                    }
                }
            }
        }
    }
    outer
}

/// FR-356-AC-10: a parameter type 100,000 `Box<dyn Tr<…>>` levels deep
/// around a closure, built directly, is walked on a 512 KiB stack and the
/// closure found once, through the parameter.
#[trace("TC-3246", "FR-356-AC-10")]
#[test]
fn a_closure_under_100000_trait_objects_is_found_on_a_small_stack() {
    let found = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut ty: syn::Type = syn::parse_quote!(Box<dyn Fn()>);
            for _ in 0..100_000 {
                ty = boxed_trait_object(ty);
            }
            // Leaked: syn's own `Drop` is recursive.
            let ty: &'static syn::Type = Box::leak(Box::new(ty));
            let checker = super::Check {
                policy: &data::FSL,
                index: super::index::one_target(&[]),
                items: std::collections::HashMap::new(),
                entries: std::collections::BTreeSet::new(),
                codec: std::collections::BTreeSet::new(),
            };
            let mut walk = super::Taken {
                reject_replay_decisions: false,
                generics: std::collections::HashMap::new(),
                self_type: None,
                seen: std::collections::BTreeSet::new(),
                expanding: std::collections::BTreeSet::new(),
                supertraits: std::collections::BTreeSet::new(),
                found: std::collections::BTreeMap::new(),
            };
            checker.taken(&mut walk, ty, 0, "parameter");
            walk.found
        })
        .expect("spawn the small-stack thread")
        .join()
        .expect("the small-stack thread finishes");
    assert_eq!(
        found,
        std::collections::BTreeMap::from([(
            "closure".to_owned(),
            std::collections::BTreeSet::from(["parameter".to_owned()])
        )])
    );
}

/// FR-356-AC-10: a `#[path]` cycle in a target's module files is refused at
/// the declaration that closes it, naming that file, instead of being walked
/// without end.
#[trace("TC-3247", "FR-356-AC-10")]
#[test]
fn a_path_cycle_between_module_files_is_refused() {
    let fixture = Fixture::new();
    fixture
        .write("fsl-replay/src/lib.rs", "#[path = \"a.rs\"]\npub mod a;\n")
        .write("fsl-replay/src/a.rs", "#[path = \"lib.rs\"]\npub mod b;\n");
    let error = check(fixture.0.path(), &BARE)
        .expect_err("the cycle is refused")
        .to_string();
    assert!(
        error.contains("fsl-replay/src/a.rs declares module `b` as ")
            && error.contains("fsl-replay/src/lib.rs, which is already open on its module path"),
        "{error}"
    );
}

#[trace("FR-1051-AC-4")]
#[test]
fn r64_checks_the_real_cross_crate_request_for_producer_fields() {
    let fixture = Fixture::new();
    fixture.checker(
        "use fsl_replay_base::vocabulary::PlanCertificateCheckRequest;
         pub fn check_plan_certificate(request: PlanCertificateCheckRequest<'_>) {}",
    );
    let policy = Policy {
        routes: &["R-64"],
        check_entries: &[("fsl_replay::certificate::check_plan_certificate", &["R-64"])],
        ..BARE
    };
    let real = include_str!("../../../fsl-replay-base/src/certificate/plan/checker/vocabulary.rs");
    let forbidden = "check entry fsl_replay::certificate::check_plan_certificate takes producer-built ModelSystem through request.system";
    fixture.replay_base("vocabulary", real);
    fixture.package("fsl-replay-base", "fsl-eval = { path = \"../fsl-eval\" }\n");
    let result = fixture.run(&policy);
    assert!(
        !result
            .findings
            .iter()
            .any(|line| line.contains("takes producer-built")),
        "{:?}",
        result.findings
    );
    let forged = real.replace(
        "pub struct PlanCertificateCheckRequest<'a> {",
        "pub struct PlanCertificateCheckRequest<'a> { pub system: &'a fsl_eval::simulation::model::ModelSystem<'a>,",
    );
    fixture.replay_base("vocabulary", &forged);
    fixture.package("fsl-replay-base", "fsl-eval = { path = \"../fsl-eval\" }\n");
    let result = fixture.run(&policy);
    assert!(
        result.findings.iter().any(|line| line == forbidden),
        "{:?}",
        result.findings
    );
}

/// FR-248-AC-6: the schedule subject of EN-7 is a producer-built type, so a
/// closed-form check entry taking it, or a type holding it, fails, and a
/// checker subject that exposes it fails the subject guards.
#[trace("FR-1051-AC-4")]
#[test]
fn a_closed_form_check_entry_taking_the_producer_schedule_subject_fails() {
    let fixture = Fixture::new();
    fixture.checker(
        "use fsl_eval::simulation::model::ScheduleSubject;
pub struct Request<'a> {
    pub subject: &'a ScheduleSubject,
}
pub fn recompute(subject: &ScheduleSubject) {}
pub fn settle(request: Request<'_>) {}
",
    );
    let outcome = fixture.run(&Policy {
        routes: &["R-45"],
        check_entries: &[
            ("fsl_replay::certificate::recompute", &["R-45"]),
            ("fsl_replay::certificate::settle", &["R-45"]),
        ],
        ..BARE
    });
    let entry = "check entry fsl_replay::certificate";
    assert_eq!(
        outcome.findings,
        [
            format!("{entry}::recompute takes producer-built ScheduleSubject through subject"),
            format!("{entry}::settle takes producer-built ScheduleSubject through request.subject"),
        ]
    );
}

/// FR-248-AC-6: `CheckedSchedule` holds its subject privately and returns
/// none; a public holding field, or a method returning the subject, fails.
#[trace("FR-1051-AC-4")]
#[test]
fn a_schedule_subject_holder_that_exposes_the_producer_subject_fails() {
    const SCHEDULE: &[Subject] = &[Subject {
        item: "fsl_replay::certificate::CheckedSchedule",
        constructors: &[(
            "fsl_replay::certificate::CheckedSchedule::from_checked",
            &["R-45"],
        )],
    }];
    let policy = Policy {
        routes: &["R-45"],
        subjects: SCHEDULE,
        ..BARE
    };
    let source = |field: &str, extra: &str| {
        format!(
            "use fsl_eval::simulation::model::ScheduleSubject;
pub struct CheckedSchedule {{
    {field}subject: ScheduleSubject,
}}
impl CheckedSchedule {{
    pub fn from_checked() -> CheckedSchedule {{ loop {{}} }}
    pub fn recompute(&self, count: u32) -> u32 {{ count }}
}}
{extra}
"
        )
    };
    let clean = Fixture::new();
    clean.checker(&source("", ""));
    let outcome = clean.run(&policy);
    assert!(outcome.passed(), "{}", outcome.report());

    let cases = [
        (
            source("pub ", ""),
            "field subject is visible outside its module",
        ),
        (
            source(
                "",
                "impl CheckedSchedule { pub fn leak(&self) -> &ScheduleSubject { &self.subject } }",
            ),
            "fsl_replay::certificate::CheckedSchedule::leak takes or returns producer-built ScheduleSubject",
        ),
    ];
    for (text, expected) in cases {
        let fixture = Fixture::new();
        fixture.checker(&text);
        let outcome = fixture.run(&policy);
        assert!(
            any_line(&outcome.findings, expected),
            "{expected}: {}",
            outcome.report()
        );
    }
}
