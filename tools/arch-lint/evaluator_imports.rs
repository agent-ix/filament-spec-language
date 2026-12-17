// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-060 T12-H and FR-400-AC-2: the source guard for the evaluator's checker
//! dependency. A path is judged by the module that defines the item it reaches
//! ([`crate::reexports`]), so a re-export or an alias does not hide a checker
//! item.

use std::fmt;
use std::path::Path;

use ix_trace_rs::implements;

use crate::error::Result;
use crate::expiry;
use crate::reexports::{Form, Reference, Segments, Workspace};

const ALLOWED_CHECK_ITEMS: [&str; 2] = ["ValueFunctionFamily", "ProtocolClauseFamily"];
/// The checker-side record, and the accessor that hands it out.
const RECORD: &str = "SourceCheckedGraph";
const RECORD_ACCESSOR: &str = "checker_record";
/// The facade and the rank-3 member crate that defines what it re-exports
/// (ADR-041). A path is a checker path in either.
const SEMANTICS_CRATES: [&str; 2] = ["fsl_semantics", "fsl_semantics_check"];
const WRONG_SNAPSHOT_CAUSE_PATH: [&str; 3] =
    ["filament_semantic_value", "call", "WrongSnapshotCause"];

/// Why an entry may stand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Class {
    /// A function that builds checked terms from a package, or a type of its
    /// signature.
    PackageAdmission,
    /// A source metadata value paired with a checker-produced value.
    PairedSourceMetadata,
}

/// A checker item the evaluator may still reach.
#[derive(Clone, Copy, Debug)]
pub struct Allowance {
    /// The defining path under the checker crate; it covers what is under it.
    pub item: &'static str,
    /// Why it may stand.
    pub class: Class,
    /// The ticket that removes the reference.
    pub owner: &'static str,
    /// Exactly how many references reach it.
    pub sites: usize,
    /// The last day (year, month, day) the entry may stand.
    pub expires: (i64, u32, u32),
}

/// QSL-4442 owns the reviewed package-admission exceptions enumerated below.
const fn admission(item: &'static str, sites: usize) -> Allowance {
    Allowance {
        item,
        class: Class::PackageAdmission,
        owner: "QSL-4442",
        sites,
        expires: (2027, 3, 31),
    }
}

const fn paired_source_metadata(item: &'static str, sites: usize) -> Allowance {
    Allowance {
        item,
        class: Class::PairedSourceMetadata,
        owner: "QSL-4442",
        sites,
        expires: (2027, 3, 31),
    }
}

const fn current_admission(item: &'static str, sites: usize) -> Allowance {
    Allowance {
        item,
        class: Class::PackageAdmission,
        owner: "QSL-4845",
        sites,
        expires: (2027, 3, 31),
    }
}

/// The package-admission items shipped `fsl-eval` reaches (FR-060 T12-H).
const ALLOWED: [Allowance; 20] = [
    admission("check::assemble::refusal::AssemblyRefusal", 1),
    current_admission("check::hyper_clause::package_hyper_clause", 1),
    current_admission(
        "check::hyper_clause::PackageHyperForm",
        2,
    ),
    current_admission(
        "check::probabilistic::claim::PackageProbabilityClaimForm",
        2,
    ),
    current_admission(
        "check::source_facts::probabilistic::ProbabilisticModelFacts",
        1,
    ),
    current_admission("check::source_facts::hyper::HyperClauseFacts", 1),
    current_admission("check::temporal_clause::timed::ModelTimeSource", 1),
    current_admission("check::graph_facts::ClaimRef", 3),
    admission(
        "check::probabilistic::model::package::PackageProbabilistic",
        1,
    ),
    admission(
        "check::probabilistic::model::package::PackageProbabilisticRefusal",
        1,
    ),
    admission(
        "check::probabilistic::model::package::package_probabilistic_model",
        1,
    ),
    admission("check::state_graph_claim::PackageStateGraphForm", 2),
    admission("check::state_graph_claim::package_state_graph_claim", 1),
    current_admission("check::temporal_clause::ClauseCheck", 3),
    current_admission("check::temporal_clause::PackageClauseRefusal", 11),
    admission("check::temporal_clause::package::model_time_binding", 1),
    admission("check::temporal_clause::package::package_clause", 1),
    admission(
        "check::temporal_clause::package::package_model_time_clause",
        1,
    ),
    admission("check::temporal_clause::package::package_run_clause", 1),
    paired_source_metadata("source::hyper_clause_metadata", 1),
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
    /// For a finding an allowance may cover, the defining path under
    /// `fsl_semantics`.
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

fn is_check(path: &[String]) -> bool {
    matches!(path, [krate, module, ..] if in_semantics(krate) && module == "check")
}

fn in_semantics(krate: &str) -> bool {
    SEMANTICS_CRATES.contains(&krate)
}

fn is_marker(path: &[String]) -> bool {
    path.iter()
        .any(|item| ALLOWED_CHECK_ITEMS.contains(&item.as_str()))
}

/// The checker item that the public signature of the item at `path`, defined
/// in `fsl-semantics` outside `check`, names.
#[implements("FR-060-AC-14")]
#[ix_trace_rs::string_edge]
fn signature_names_checker(workspace: &Workspace, path: &[String]) -> Option<(Segments, Segments)> {
    if path.first().is_none_or(|krate| !in_semantics(krate)) || is_check(path) {
        return None;
    }
    // `path` may carry associated segments after the item.
    (2..=path.len()).find_map(|length| {
        let item = &path[..length];
        let named = workspace
            .signature_definitions(item)
            .into_iter()
            .find(|named| is_check(named) && !is_marker(named))?;
        Some((item.to_vec(), named))
    })
}

/// What the definitions `reference` reaches break.
#[implements("FR-060-AC-14", "FR-060-AC-16", "FR-400-AC-2", "FR-400-AC-79")]
#[ix_trace_rs::string_edge]
fn judge(workspace: &Workspace, reference: &Reference, out: &mut Vec<Finding>) {
    let mut written = reference.written.join("::");
    if reference.form == Form::Glob {
        written.push_str("::*");
    }
    // No allowance covers the checker record or its accessor.
    let record = |what: &str| finding(reference, format!("{what}: `{written}`"), None);
    if reference.form == Form::Method {
        if reference.written.iter().any(|name| name == RECORD_ACCESSOR) {
            out.push(record("call of the checker record accessor"));
        }
        return;
    }
    if reference.written.iter().any(|name| name == RECORD) {
        out.push(record("names the checker record"));
        return;
    }
    // A one-segment path names something a `use` brought in, and that `use`
    // is judged itself.
    if reference.form == Form::Path && reference.written.len() < 2 {
        return;
    }
    if reference
        .written
        .last()
        .is_some_and(|name| name == RECORD_ACCESSOR)
    {
        out.push(record("names the checker record accessor"));
        return;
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
        if path.first().is_some_and(|krate| krate == "fsl_forms") {
            out.push(finding(
                reference,
                through("forbidden fsl_forms path"),
                None,
            ));
        } else if path.last().is_some_and(|name| name == RECORD) {
            out.push(finding(
                reference,
                through("names the checker record"),
                None,
            ));
        } else if is_check(&path) {
            if !is_marker(&path) {
                out.push(finding(
                    reference,
                    through("forbidden fsl_semantics::check path"),
                    Some(path[1..].join("::")),
                ));
            }
        } else if let Some((item, named)) = signature_names_checker(workspace, &path) {
            out.push(finding(
                reference,
                format!(
                    "{} whose signature names `{}`",
                    through("item outside check"),
                    named.join("::")
                ),
                Some(item[1..].join("::")),
            ));
        }
    }
}

/// Each non-private glob re-export of `check` that `fsl-semantics` or
/// `fsl-semantics-check` writes outside `check`, whether or not the evaluator uses it.
#[implements("FR-060-AC-15")]
#[ix_trace_rs::string_edge]
fn exported_checker_globs(workspace: &Workspace) -> impl Iterator<Item = Finding> + '_ {
    SEMANTICS_CRATES
        .iter()
        .flat_map(|krate| workspace.references(krate))
        .filter(|reference| {
            reference.form == Form::Glob && reference.exported && !is_check(&reference.module)
        })
        .filter(|reference| {
            workspace
                .from_module(&reference.module, &reference.written)
                .iter()
                .flat_map(|candidate| workspace.definitions(candidate))
                .any(|target| is_check(&target))
        })
        .map(|reference| {
            let written = reference.written.join("::");
            finding(
                reference,
                format!("glob re-export of fsl_semantics::check: `{written}::*`"),
                None,
            )
        })
}

/// Every violation in the shipped `fsl-eval` code under `root`, and every
/// glob re-export of `check` in `fsl-semantics`, before any allowance.
#[implements("FR-400-AC-2", "FR-400-AC-79")]
#[ix_trace_rs::string_edge]
pub fn violations(root: &Path) -> Result<Vec<Finding>> {
    let workspace = Workspace::load(root)?;
    let mut findings = Vec::new();
    let mut wrong_snapshot_cause_is_well_owned = false;
    for reference in workspace.references("fsl_eval") {
        judge(&workspace, reference, &mut findings);
        let written = &reference.written;
        if reference.form != Form::Method
            && written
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
    findings.extend(exported_checker_globs(&workspace));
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

    /// The fixture's own `globbed` module re-exports `check` by glob.
    const GLOB: &str =
        "fsl-semantics/src/globbed.rs:1: glob re-export of fsl_semantics::check: `super::check::*`";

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
            .filter(|found| found != GLOB)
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
            class: Class::PackageAdmission,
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

    /// The fake FSL tree of the FR-060 T12-H criteria: `eval` is the one
    /// shipped `fsl-eval` module, `source` the facade of `fsl-semantics`.
    fn t12h(source: &str, eval: &str) -> Vec<String> {
        let lib = format!("{CAUSE}mod planted;\n");
        let root = tree(&[
            (
                "fsl-semantics/src/lib.rs",
                "pub mod check;\n\
                 pub mod source;\n\
                 pub use check::Bar as Baz;\n",
            ),
            (
                "fsl-semantics/src/check.rs",
                "pub struct Foo;\n\
                 pub struct Bar;\n\
                 pub struct Graph;\n\
                 pub struct SourceCheckedGraph;\n\
                 pub struct ValueFunctionFamily;\n",
            ),
            ("fsl-semantics/src/source.rs", source),
            ("fsl-eval/src/lib.rs", &lib),
            ("fsl-eval/src/planted.rs", eval),
        ]);
        violations(root.path())
            .expect("scan the fixture")
            .iter()
            .map(ToString::to_string)
            .collect()
    }

    #[trace("FR-060-AC-14", "FR-400-AC-79")]
    #[test]
    fn re_exports_and_signatures_that_reach_check_are_findings() {
        let source = "pub use crate::check::Foo;\n\
             pub use crate::check::ValueFunctionFamily;\n\
             use crate::check::Graph;\n\
             pub fn read(_: &Graph) {}\n\
             pub struct Wrapper;\n\
             impl Wrapper { pub fn graph(&self) -> Option<&crate::check::Graph> { None } }\n\
             pub struct Hidden { graph: Graph }\n\
             pub fn marked(_: &crate::check::ValueFunctionFamily) {}\n";
        let eval = "use fsl_semantics::source::Foo;\n\
             use fsl_semantics::Baz;\n\
             use fsl_semantics::source::read;\n\
             use fsl_semantics::source::Wrapper;\n\
             use fsl_semantics::source::{Hidden, marked, ValueFunctionFamily};\n\
             #[cfg(test)]\n\
             mod tests { use fsl_semantics::source::Foo; }\n";
        let found = |line: usize, rest: &str| format!("fsl-eval/src/planted.rs:{line}: {rest}");
        let check = |line: usize, written: &str, defined: &str| {
            found(
                line,
                &format!(
                    "forbidden fsl_semantics::check path: `{written}` is defined at \
                     `fsl_semantics::check::{defined}`"
                ),
            )
        };
        let signature = |line: usize, written: &str| {
            found(
                line,
                &format!(
                    "item outside check: `{written}` whose signature names \
                     `fsl_semantics::check::Graph`"
                ),
            )
        };
        assert_eq!(
            t12h(source, eval),
            vec![
                check(1, "fsl_semantics::source::Foo", "Foo"),
                check(2, "fsl_semantics::Baz", "Bar"),
                signature(3, "fsl_semantics::source::read"),
                signature(4, "fsl_semantics::source::Wrapper"),
            ]
        );
    }

    #[trace("FR-060-AC-14", "FR-400-AC-79")]
    #[test]
    fn a_facade_path_that_reaches_the_check_crate_is_a_finding() {
        let lib = format!("{CAUSE}mod planted;\n");
        let root = tree(&[
            (
                "fsl-semantics-check/src/lib.rs",
                "pub mod check;\npub mod source;\n",
            ),
            (
                "fsl-semantics-check/src/check.rs",
                "pub struct Foo;\npub struct Graph;\n",
            ),
            (
                "fsl-semantics-check/src/source.rs",
                "pub fn read(_: &crate::check::Graph) {}\n",
            ),
            (
                "fsl-semantics/src/lib.rs",
                "pub mod check { pub use fsl_semantics_check::check::Foo; }\n\
                 pub mod source { pub use fsl_semantics_check::source::read; }\n",
            ),
            ("fsl-eval/src/lib.rs", &lib),
            (
                "fsl-eval/src/planted.rs",
                "use fsl_semantics::check::Foo;\nuse fsl_semantics::source::read;\n",
            ),
        ]);
        let found: Vec<String> = violations(root.path())
            .expect("scan the fixture")
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(
            found,
            vec![
                "fsl-eval/src/planted.rs:1: forbidden fsl_semantics::check path: \
                 `fsl_semantics::check::Foo` is defined at `fsl_semantics_check::check::Foo`",
                "fsl-eval/src/planted.rs:2: item outside check: `fsl_semantics::source::read` is \
                 defined at `fsl_semantics_check::source::read` whose signature names \
                 `fsl_semantics_check::check::Graph`",
            ]
        );
    }

    #[trace("FR-060-AC-15")]
    #[test]
    fn a_public_glob_re_export_of_check_is_one_finding() {
        let finding = "fsl-semantics/src/source.rs:1: glob re-export of fsl_semantics::check: \
                       `crate::check::*`";
        for visibility in ["pub", "pub(crate)"] {
            assert_eq!(
                t12h(&format!("{visibility} use crate::check::*;\n"), ""),
                vec![finding],
                "{visibility}"
            );
        }
        assert!(t12h("use crate::check::*;\n", "").is_empty());
    }

    #[trace("FR-060-AC-16")]
    #[test]
    fn the_checker_record_and_its_accessor_are_findings() {
        let found = t12h(
            "",
            "fn call(p: &P) { p.checker_record(); }\n\
             fn name(_: &other::SourceCheckedGraph) {}\n\
             fn value() { let _ = P::checker_record; }\n\
             fn mac(p: &P) { assert!(p.checker_record().is_ok()); }\n\
             fn field(p: &P) { let _ = p.checker_record; }\n\
             #[cfg(test)]\n\
             fn test_only(p: &P) { p.checker_record(); }\n",
        );
        let at = |line: usize, rest: &str| format!("fsl-eval/src/planted.rs:{line}: {rest}");
        assert_eq!(
            found,
            vec![
                at(1, "call of the checker record accessor: `checker_record`"),
                at(2, "names the checker record: `other::SourceCheckedGraph`"),
                at(3, "names the checker record accessor: `P::checker_record`"),
                at(4, "call of the checker record accessor: `checker_record`"),
            ]
        );
    }

    #[trace("FR-400-AC-80")]
    #[test]
    fn the_allowance_list_names_exact_admission_and_metadata_sites() {
        assert_eq!(ALLOWED.len(), 20);
        assert_eq!(ALLOWED.iter().map(|entry| entry.sites).sum::<usize>(), 37);
        assert_eq!(
            ALLOWED
                .iter()
                .filter(|entry| entry.class == Class::PackageAdmission)
                .count(),
            19
        );
        assert!(ALLOWED.iter().any(|entry| {
            entry.item == "source::hyper_clause_metadata"
                && entry.class == Class::PairedSourceMetadata
                && entry.sites == 1
        }));
        for entry in &ALLOWED {
            let expected_owner = match entry.item {
                "check::hyper_clause::package_hyper_clause"
                | "check::hyper_clause::PackageHyperForm"
                | "check::probabilistic::claim::PackageProbabilityClaimForm"
                | "check::source_facts::probabilistic::ProbabilisticModelFacts"
                | "check::source_facts::hyper::HyperClauseFacts"
                | "check::temporal_clause::timed::ModelTimeSource"
                | "check::graph_facts::ClaimRef"
                | "check::temporal_clause::ClauseCheck"
                | "check::temporal_clause::PackageClauseRefusal" => "QSL-4845",
                _ => "QSL-4442",
            };
            assert_eq!(
                (entry.owner, entry.expires),
                (expected_owner, (2027, 3, 31)),
                "{}",
                entry.item
            );
        }
        for (item, sites, class) in [
            (
                "check::temporal_clause::ClauseCheck",
                3,
                Class::PackageAdmission,
            ),
            (
                "check::temporal_clause::PackageClauseRefusal",
                11,
                Class::PackageAdmission,
            ),
            (
                "check::hyper_clause::package_hyper_clause",
                1,
                Class::PackageAdmission,
            ),
            (
                "check::hyper_clause::PackageHyperForm",
                2,
                Class::PackageAdmission,
            ),
            (
                "check::probabilistic::claim::PackageProbabilityClaimForm",
                2,
                Class::PackageAdmission,
            ),
            (
                "check::source_facts::hyper::HyperClauseFacts",
                1,
                Class::PackageAdmission,
            ),
            (
                "check::source_facts::probabilistic::ProbabilisticModelFacts",
                1,
                Class::PackageAdmission,
            ),
            (
                "check::temporal_clause::timed::ModelTimeSource",
                1,
                Class::PackageAdmission,
            ),
            (
                "check::graph_facts::ClaimRef",
                3,
                Class::PackageAdmission,
            ),
        ] {
            assert!(ALLOWED.iter().any(|entry| {
                entry.item == item && entry.sites == sites && entry.class == class
            }), "missing exact allowance for {item}");
        }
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
