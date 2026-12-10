// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-2's source guard for the evaluator's checker dependency. A path
//! is judged by the module that defines the item it reaches
//! ([`crate::reexports`]), so a re-export or an alias does not hide a checker
//! item.

use std::fmt;
use std::path::Path;

use ix_trace_rs::implements;

use crate::error::Result;
use crate::expiry;
use crate::reexports::{Form, Reference, Segments, Workspace};

const ALLOWED_CHECK_ITEMS: [&str; 2] = ["ValueFunctionFamily", "ProtocolClauseFamily"];
const WRONG_SNAPSHOT_CAUSE_PATH: [&str; 3] =
    ["filament_semantic_value", "call", "WrongSnapshotCause"];

/// A checker item the evaluator may still reach.
#[derive(Clone, Copy, Debug)]
pub struct Allowance {
    /// The defining path under `fsl_semantics`; it covers what is under it.
    pub item: &'static str,
    /// The ticket that removes the reference.
    pub owner: &'static str,
    /// Exactly how many references reach it.
    pub sites: usize,
    /// The last day (year, month, day) the entry may stand.
    pub expires: (i64, u32, u32),
}

const fn allow(item: &'static str, owner: &'static str, sites: usize) -> Allowance {
    Allowance {
        item,
        owner,
        sites,
        expires: (2027, 3, 31),
    }
}

/// The checker items shipped `fsl-eval` reaches today, by the ticket that
/// removes each: QSL-4446 moves the data to `filament-checked`, and QSL-4417
/// gives the package-admission functions their own module.
const ALLOWED: [Allowance; 45] = [
    allow("check::SourceCheckedGraph", "QSL-4446", 22),
    allow("check::ExpressionRecord", "QSL-4446", 5),
    allow("check::ClauseStepReads", "QSL-4446", 1),
    allow("check::abstraction::AbstractionKey", "QSL-4446", 3),
    allow("check::check::EnumBinding", "QSL-4446", 2),
    allow("check::check::Scope", "QSL-4446", 2),
    allow("check::evaluator::STUTTER_TEXT", "QSL-4446", 1),
    allow("check::evaluator::access_ordering", "QSL-4446", 5),
    allow("check::evaluator::channel_capacity", "QSL-4446", 2),
    allow("check::evaluator::channel_delivery", "QSL-4446", 1),
    allow("check::evaluator::channel_overflow", "QSL-4446", 1),
    allow("check::evaluator::decodable_argument", "QSL-4446", 1),
    allow(
        "check::evaluator::fairness_preserving_copy_group",
        "QSL-4446",
        2,
    ),
    allow(
        "check::hyper_clause::lowering::operation_text",
        "QSL-4446",
        1,
    ),
    allow("check::node_key::ApplicationTerm", "QSL-4446", 2),
    allow("check::node_key::BodyTerm", "QSL-4446", 3),
    allow("check::node_key::Operator", "QSL-4446", 6),
    allow(
        "check::operation_clause::operation_clause_member",
        "QSL-4446",
        2,
    ),
    allow(
        "check::refinement::RefinementV2EncodingError",
        "QSL-4446",
        3,
    ),
    allow("check::refusal::PredicateRole", "QSL-4446", 21),
    allow("check::refusal::TimeUnitCause", "QSL-4446", 3),
    allow(
        "check::reward_evaluator::RewardEvaluationFailure",
        "QSL-4446",
        3,
    ),
    allow("check::reward_evaluator::RewardEvaluator", "QSL-4446", 1),
    allow(
        "check::source_facts::hyper::HyperClauseFacts",
        "QSL-4446",
        1,
    ),
    allow("check::source_facts::hyper::RelationFacts", "QSL-4446", 1),
    allow(
        "check::source_facts::probabilistic::ProbabilisticModelFacts",
        "QSL-4446",
        3,
    ),
    allow(
        "check::source_facts::refinement::RefinementFacts",
        "QSL-4446",
        1,
    ),
    allow("check::state_graph_claim::node_predicates", "QSL-4446", 3),
    allow(
        "check::temporal_clause::timed::ModelTimeSource",
        "QSL-4446",
        2,
    ),
    allow(
        "check::temporal_clause::view::clause_step_reads",
        "QSL-4446",
        1,
    ),
    allow("check::terminal::TerminalKeys", "QSL-4446", 2),
    allow("check::timed_model::timed_by", "QSL-4446", 1),
    allow("check::assemble::refusal::AssemblyRefusal", "QSL-4417", 1),
    allow("check::hyper_clause::package_hyper_clause", "QSL-4417", 2),
    allow(
        "check::probabilistic::model::package::PackageProbabilistic",
        "QSL-4417",
        1,
    ),
    allow(
        "check::probabilistic::model::package::PackageProbabilisticRefusal",
        "QSL-4417",
        1,
    ),
    allow(
        "check::probabilistic::model::package::package_probabilistic_model",
        "QSL-4417",
        1,
    ),
    allow(
        "check::state_graph_claim::PackageStateGraphForm",
        "QSL-4417",
        2,
    ),
    allow(
        "check::state_graph_claim::package_state_graph_claim",
        "QSL-4417",
        1,
    ),
    allow("check::temporal_clause::ClauseCheck", "QSL-4417", 2),
    allow(
        "check::temporal_clause::PackageClauseRefusal",
        "QSL-4417",
        1,
    ),
    allow(
        "check::temporal_clause::package::model_time_binding",
        "QSL-4417",
        1,
    ),
    allow(
        "check::temporal_clause::package::package_clause",
        "QSL-4417",
        1,
    ),
    allow(
        "check::temporal_clause::package::package_model_time_clause",
        "QSL-4417",
        1,
    ),
    allow(
        "check::temporal_clause::package::package_run_clause",
        "QSL-4417",
        1,
    ),
];

/// One shipped `fsl-eval` source violation of the FR-400-AC-2 import boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Finding {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The 1-based line containing the violation, when it has a source location.
    pub line: Option<usize>,
    /// The path or missing import that violates the boundary.
    pub item: String,
    /// For a checker item, its defining path under `fsl_semantics`.
    pub defined: Option<String>,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(line) = self.line {
            write!(f, "{}:{}: {}", self.file, line, self.item)
        } else {
            write!(f, "{}: {}", self.file, self.item)
        }
    }
}

fn finding(reference: &Reference, item: String, defined: Option<String>) -> Finding {
    Finding {
        file: reference.file.clone(),
        line: Some(reference.line),
        item,
        defined,
    }
}

/// What the definitions `reference` reaches break.
#[implements("FR-400-AC-2", "FR-400-AC-79")]
#[ix_trace_rs::string_edge]
fn judge(workspace: &Workspace, reference: &Reference, out: &mut Vec<Finding>) {
    // A one-segment path names something a `use` brought in, and that `use`
    // is judged itself.
    if reference.form == Form::Path && reference.written.len() < 2 {
        return;
    }
    let mut written = reference.written.join("::");
    if reference.form == Form::Glob {
        written.push_str("::*");
    }
    let mut reached: Vec<Segments> = Vec::new();
    for candidate in workspace.from_module(&reference.module, &reference.written) {
        reached.extend(workspace.definitions(&candidate));
        if reference.form == Form::Glob {
            for name in workspace.glob_names(&candidate) {
                reached.extend(workspace.definitions(&name));
            }
        }
    }
    // One reference is one site, however many ways it resolves.
    reached.sort();
    reached.dedup();
    for path in reached {
        let through = |what: &str| {
            let defined = path.join("::");
            if defined == written {
                format!("{what}: `{written}`")
            } else {
                format!("{what}: `{written}` is defined at `{defined}`")
            }
        };
        match path.as_slice() {
            [krate, ..] if krate == "fsl_forms" => {
                out.push(finding(
                    reference,
                    through("forbidden fsl_forms path"),
                    None,
                ));
            }
            [krate, module, rest @ ..] if krate == "fsl_semantics" && module == "check" => {
                let marker = rest
                    .iter()
                    .any(|item| ALLOWED_CHECK_ITEMS.contains(&item.as_str()));
                if !marker {
                    out.push(finding(
                        reference,
                        through("forbidden fsl_semantics::check path"),
                        Some(path[1..].join("::")),
                    ));
                }
            }
            _ => {}
        }
    }
}

/// Every violation in the shipped `fsl-eval` code under `root`, before any
/// allowance.
#[implements("FR-400-AC-2", "FR-400-AC-79")]
#[ix_trace_rs::string_edge]
pub fn violations(root: &Path) -> Result<Vec<Finding>> {
    let workspace = Workspace::load(root)?;
    let mut findings = Vec::new();
    let mut wrong_snapshot_cause_is_well_owned = false;
    for reference in workspace.references("fsl_eval") {
        judge(&workspace, reference, &mut findings);
        let written = &reference.written;
        if written
            .last()
            .is_some_and(|segment| segment == "WrongSnapshotCause")
        {
            if written
                .iter()
                .map(String::as_str)
                .eq(WRONG_SNAPSHOT_CAUSE_PATH)
            {
                wrong_snapshot_cause_is_well_owned = true;
            } else {
                findings.push(finding(
                    reference,
                    format!(
                        "WrongSnapshotCause must come from filament_semantic_value::call: `{}`",
                        written.join("::")
                    ),
                    None,
                ));
            }
        }
    }
    if !wrong_snapshot_cause_is_well_owned {
        findings.push(Finding {
            file: "fsl-eval/src".to_owned(),
            line: None,
            item: "missing required path `filament_semantic_value::call::WrongSnapshotCause`"
                .to_owned(),
            defined: None,
        });
    }
    // Two references on one line stay two: allowances count them.
    findings.sort_by(|left, right| {
        (&left.file, left.line, &left.item).cmp(&(&right.file, right.line, &right.item))
    });
    Ok(findings)
}

/// Drop the findings `allowances` cover on day `today`, and add one for each
/// entry that has expired or whose references are not exactly as many as it
/// records. The references of an entry that has too many are kept, so that
/// the new one can be found.
#[implements("FR-400-AC-80")]
#[ix_trace_rs::string_edge]
pub fn apply_allowances(
    findings: Vec<Finding>,
    allowances: &[Allowance],
    today: i64,
) -> Vec<Finding> {
    let covers = |allowance: &Allowance, finding: &Finding| {
        finding.defined.as_deref().is_some_and(|defined| {
            defined
                .strip_prefix(allowance.item)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
        })
    };
    let mut problems = Vec::new();
    let mut admitted = Vec::new();
    for allowance in allowances {
        let mut problem = |what: String| {
            problems.push(Finding {
                file: "tools/arch-lint/evaluator_imports.rs".to_owned(),
                line: None,
                item: format!(
                    "allowance `{}` ({}) {what}",
                    allowance.item, allowance.owner
                ),
                defined: None,
            });
        };
        let (year, month, day) = allowance.expires;
        if today > expiry::days_from_civil(year, month, day) {
            problem("has expired".to_owned());
        }
        let found = findings
            .iter()
            .filter(|finding| covers(allowance, finding))
            .count();
        if found != allowance.sites {
            problem(format!(
                "records {} references and {found} reach it",
                allowance.sites
            ));
        }
        if found <= allowance.sites {
            admitted.push(allowance);
        }
    }
    findings
        .into_iter()
        .filter(|finding| !admitted.iter().any(|entry| covers(entry, finding)))
        .chain(problems)
        .collect()
}

/// Scan shipped `fsl-eval/src` for disallowed imports and the required cause owner.
#[implements("FR-400-AC-2")]
pub fn scan(root: &Path) -> Result<Vec<Finding>> {
    Ok(apply_allowances(
        violations(root)?,
        &ALLOWED,
        expiry::today(),
    ))
}

/// Run FR-400-AC-2 and report any forbidden evaluator imports.
#[implements("FR-400-AC-2")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let findings = scan(root)?;
    let mut report = String::from("FR-400 evaluator import check\n");
    if findings.is_empty() {
        report.push_str("  PASS\n");
    } else {
        report.push_str("  FAIL\n");
        for finding in &findings {
            report.push_str(&format!("  {finding}\n"));
        }
    }
    Ok((report, findings.is_empty()))
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use ix_trace_rs::trace;

    use super::*;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("arch-lint has a workspace root parent")
            .to_path_buf()
    }

    fn tree(files: &[(&str, &str)]) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("temporary root");
        for (file, source) in files {
            let path = root.path().join(file);
            fs::create_dir_all(path.parent().expect("source parent")).expect("create");
            fs::write(path, source).expect("write fixture");
        }
        root
    }

    /// Satisfies the required `WrongSnapshotCause` import.
    const CAUSE: &str = "use filament_semantic_value::call::WrongSnapshotCause;\n";

    /// The violations of an `fsl-eval` whose one other module is `planted`,
    /// over a checker that re-exports itself under other paths.
    fn planted(planted: &str) -> Vec<String> {
        planted_with("", &[], planted)
    }

    /// [`planted`], with `root_items` at the `fsl-eval` crate root and `extra`
    /// files in the tree.
    fn planted_with(root_items: &str, extra: &[(&str, &str)], planted: &str) -> Vec<String> {
        let lib = format!("{CAUSE}{root_items}mod planted;\n");
        let mut files = vec![
            (
                "fsl-semantics/src/lib.rs",
                "pub mod check;\n\
                 pub mod source;\n\
                 pub mod model;\n\
                 pub mod globbed;\n\
                 pub use check::Graph as Renamed;\n\
                 pub use check::{PackageDeclarations, ValueFunctionFamily};\n",
            ),
            (
                "fsl-semantics/src/check/mod.rs",
                "pub struct PackageDeclarations;\n\
                 pub struct Graph;\n\
                 pub struct ValueFunctionFamily;\n\
                 pub mod footprint;\n",
            ),
            (
                "fsl-semantics/src/check/footprint.rs",
                "pub struct Budget;\n",
            ),
            (
                "fsl-semantics/src/source.rs",
                "pub use crate::check::footprint;\n\
                 pub use crate::check::{footprint::{Budget}, Graph};\n\
                 pub type Alias = crate::check::Graph;\n\
                 pub use crate::model::Plain;\n",
            ),
            ("fsl-semantics/src/globbed.rs", "pub use super::check::*;\n"),
            ("fsl-semantics/src/model.rs", "pub struct Plain;\n"),
            ("fsl-eval/src/lib.rs", &lib),
            ("fsl-eval/src/planted.rs", planted),
        ];
        files.extend_from_slice(extra);
        let root = tree(&files);
        violations(root.path())
            .expect("scan the fixture")
            .iter()
            .map(ToString::to_string)
            .collect()
    }

    fn reported(line: usize, written: &str, defined: &str) -> String {
        format!(
            "fsl-eval/src/planted.rs:{line}: forbidden fsl_semantics::check path: \
             `{written}` is defined at `fsl_semantics::check::{defined}`"
        )
    }

    #[trace("FR-400-AC-79")]
    #[test]
    fn a_checker_item_reached_through_a_re_export_is_reported() {
        for (written, defined) in [
            ("fsl_semantics::source::Graph", "Graph"),
            ("fsl_semantics::source::Budget", "footprint::Budget"),
            ("fsl_semantics::source::footprint", "footprint"),
            (
                "fsl_semantics::source::footprint::Budget",
                "footprint::Budget",
            ),
            ("fsl_semantics::source::Alias", "Graph"),
            ("fsl_semantics::Renamed", "Graph"),
            ("fsl_semantics::PackageDeclarations", "PackageDeclarations"),
            ("fsl_semantics::globbed::Graph", "Graph"),
        ] {
            assert_eq!(
                planted(&format!("use {written};\n")),
                vec![reported(1, written, defined)],
                "{written}"
            );
        }
    }

    #[trace("FR-400-AC-79")]
    #[test]
    fn a_checker_item_reached_through_an_aliased_import_is_reported() {
        assert_eq!(
            planted(
                "use fsl_semantics as semantics;\n\
                 use semantics::source::{self as facade, Plain};\n\
                 fn read(_: facade::Graph) {}\n\
                 fn call() {\n\
                     use semantics::source as local;\n\
                     local::footprint::Budget;\n\
                 }\n\
                 fn mac() { assert!(matches!(0, facade::Budget)); }\n"
            ),
            vec![
                reported(3, "facade::Graph", "Graph"),
                reported(6, "local::footprint::Budget", "footprint::Budget"),
                reported(8, "facade::Budget", "footprint::Budget"),
            ]
        );
        assert_eq!(
            planted("use fsl_semantics::{source::{Graph as Innocent, Plain}};\n"),
            vec![reported(1, "fsl_semantics::source::Graph", "Graph")]
        );
        assert_eq!(
            planted("use fsl_semantics::source as s;\nmod inner { use super::*; fn f(_: s::Graph) {} }\n"),
            vec![reported(2, "s::Graph", "Graph")]
        );
    }

    #[trace("FR-400-AC-79")]
    #[test]
    fn an_extern_crate_rename_at_the_root_does_not_hide_a_checker_item() {
        for root_items in [
            "extern crate fsl_semantics as sem;\n",
            "extern crate fsl_semantics as first;\nextern crate first as sem;\n",
        ] {
            assert_eq!(
                planted_with(
                    root_items,
                    &[],
                    "fn f(_: sem::source::Graph) {}\nuse sem::source::Budget;\n"
                ),
                vec![
                    reported(1, "sem::source::Graph", "Graph"),
                    reported(2, "sem::source::Budget", "footprint::Budget"),
                ],
                "{root_items}"
            );
        }
        assert_eq!(
            planted_with(
                "extern crate fsl_semantics as sem;\n",
                &[],
                "use ::sem::Renamed;\n"
            ),
            vec![reported(1, "sem::Renamed", "Graph")]
        );
    }

    #[trace("FR-400-AC-79")]
    #[test]
    fn a_cargo_package_rename_does_not_hide_a_checker_item() {
        for (manifest, shared) in [
            (
                "[dependencies]\nsem = { package = \"fsl-semantics\", path = \"..\" }\n",
                "",
            ),
            (
                "[dependencies]\nsem = { workspace = true }\n",
                "[workspace.dependencies]\nsem = { package = \"fsl-semantics\", path = \"s\" }\n",
            ),
            (
                "[target.'cfg(unix)'.dependencies]\nsem = { package = \"fsl-semantics\" }\n",
                "",
            ),
        ] {
            assert_eq!(
                planted_with(
                    "",
                    &[
                        ("Cargo.toml", shared),
                        ("fsl-eval/Cargo.toml", manifest),
                        (
                            "fsl-semantics/Cargo.toml",
                            "[package]\nname = \"fsl-semantics\"\n"
                        ),
                    ],
                    "use sem::source::Graph;\n"
                ),
                vec![reported(1, "sem::source::Graph", "Graph")],
                "{manifest}"
            );
        }
    }

    #[trace("FR-400-AC-79")]
    #[test]
    fn a_glob_import_is_judged_by_what_it_brings_in() {
        let written = "fsl_semantics::source::*";
        assert_eq!(
            planted(&format!("use {written};\n")),
            ["Graph", "footprint::Budget", "footprint"]
                .map(|defined| reported(1, written, defined))
                .to_vec()
        );
        assert!(planted("use fsl_semantics::model::*;\n").is_empty());
    }

    #[trace("FR-400-AC-79")]
    #[test]
    fn other_owners_markers_and_test_code_are_not_reported() {
        assert!(planted(
            "use fsl_semantics::source::Plain;\n\
             use fsl_semantics::ValueFunctionFamily;\n\
             #[cfg(test)]\n\
             mod tests { use fsl_semantics::source::Graph; }\n\
             #[cfg(feature = \"test-support\")]\n\
             use fsl_semantics::source::Budget;\n\
             #[cfg(test)]\n\
             mod included { include!(\"fixture.rs\"); }\n"
        )
        .is_empty());
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn planted_checker_import_is_reported_with_file_and_line() {
        assert_eq!(
            planted("use fsl_semantics::check::{ValueFunctionFamily, PackageDeclarations};\n"),
            vec![
                "fsl-eval/src/planted.rs:1: forbidden fsl_semantics::check path: \
                  `fsl_semantics::check::PackageDeclarations`"
            ]
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn planted_forms_import_is_reported_with_file_and_line() {
        assert_eq!(
            planted("use fsl_forms::Expression;\n"),
            vec!["fsl-eval/src/planted.rs:1: forbidden fsl_forms path: `fsl_forms::Expression`"]
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn wrong_snapshot_cause_owner_is_reported_with_file_and_line() {
        assert_eq!(
            planted("use another_crate::WrongSnapshotCause;\n"),
            vec![
                "fsl-eval/src/planted.rs:1: WrongSnapshotCause must come from \
                 filament_semantic_value::call: `another_crate::WrongSnapshotCause`"
            ]
        );
        let root = tree(&[("fsl-eval/src/lib.rs", "")]);
        assert_eq!(
            violations(root.path())
                .expect("scan")
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>(),
            vec![
                "fsl-eval/src: missing required path \
                 `filament_semantic_value::call::WrongSnapshotCause`"
            ]
        );
    }

    #[trace("FR-400-AC-80")]
    #[test]
    fn an_allowance_covers_its_item_only_and_must_match_and_not_expire() {
        let reached = |defined: &str| Finding {
            file: "fsl-eval/src/a.rs".to_owned(),
            line: Some(1),
            item: defined.to_owned(),
            defined: Some(defined.to_owned()),
        };
        let entry = Allowance {
            item: "check::footprint",
            owner: "QSL-1",
            sites: 2,
            expires: (2027, 1, 31),
        };
        let last_day = expiry::days_from_civil(2027, 1, 31);
        let findings = vec![
            reached("check::footprint"),
            reached("check::footprint::Budget"),
            reached("check::footprints"),
        ];
        assert_eq!(
            apply_allowances(findings.clone(), &[entry], last_day),
            vec![reached("check::footprints")]
        );
        let problems = |found: Vec<Finding>| {
            found
                .into_iter()
                .filter(|found| found.defined.is_none())
                .map(|found| found.item)
                .collect::<Vec<_>>()
        };
        let two = vec![
            reached("check::footprint"),
            reached("check::footprint::Budget"),
        ];
        assert_eq!(
            problems(apply_allowances(two, &[entry], last_day + 1)),
            ["allowance `check::footprint` (QSL-1) has expired"]
        );
        // One site more: the entry fails and its references are shown.
        let three = vec![reached("check::footprint"); 3];
        let more = apply_allowances(three.clone(), &[entry], last_day);
        assert_eq!(more[..3], three[..]);
        assert_eq!(
            problems(more),
            ["allowance `check::footprint` (QSL-1) records 2 references and 3 reach it"]
        );
        // One site fewer, and none at all: the entry must shrink or go.
        for found in [1, 0] {
            assert_eq!(
                problems(apply_allowances(
                    vec![reached("check::footprint"); found],
                    &[entry],
                    last_day
                )),
                [format!(
                    "allowance `check::footprint` (QSL-1) records 2 references and {found} reach it"
                )]
            );
        }
    }

    #[trace("FR-400-AC-80")]
    #[test]
    fn two_references_on_one_line_are_two_sites() {
        assert_eq!(
            planted("use fsl_semantics::source as s;\nfn f(_: s::Graph, _: s::Graph) {}\n"),
            vec![
                reported(2, "s::Graph", "Graph"),
                reported(2, "s::Graph", "Graph"),
            ]
        );
    }

    #[trace("FR-400-AC-2")]
    #[test]
    fn shipped_fsl_eval_sources_use_only_the_allowed_check_items() {
        let findings = scan(&workspace_root()).expect("source scan succeeds");
        assert!(
            findings.is_empty(),
            "{}",
            findings
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}
