// SPDX-License-Identifier: AGPL-3.0-or-later
//! Static architecture checks over this workspace and its IR, RT and CG
//! consumers.
//!
//! Each subcommand reads its rule data from `spec/architecture/` or from files
//! beside its source; run `arch-lint` with no arguments for the full list.
//! `arch-lint guards` and `arch-lint guards-slow` split selected checks into
//! fast and slow sets and emit each result as it completes. The `static`
//! selection excludes every rule that starts Cargo.
//!
//! `arch-lint direction` is FR-059 (backend direction, FB-05/FB-11).
//! `arch-lint api-surface` is FR-060 (the reusable API-surface check).
//! `arch-lint qualified-core` is FR-284 (ADR-029 CB-2, CB-3): no core crate
//! depends on a crate above the core or a frontend, and no core crate reads
//! ambient input or writes to the process.
//! `arch-lint trusted-base` is FR-1051: no certificate checker shares a
//! function with its producer outside its trusted base.
//! `arch-lint package-wire-rules` enforces ADR-044's reader vocabulary boundary.
#![forbid(unsafe_code)]

mod api_surface;
mod fault_helpers;
use arch_lint::error;
mod metadata;
mod package_wire_rules;
use arch_lint::layering;
mod crate_split;
mod panic_ratchet;
mod qualified_core;
mod recursion_scan;
mod reference_base;
#[cfg(test)]
mod too_many_arguments;
mod trusted_base;

use arch_lint::graph;

use std::{
    ffi::OsString,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    rc::Rc,
};

use error::{Code, Error, Result};
use ix_trace_rs::implements;

fn usage() -> Error {
    Error::new(
        Code::Usage,
        "arch-lint direction --fsl <path> --ir <path> --rt <path> --cg <path>\n\
         arch-lint api-surface --fsl <path> [--cg <path> | --fsl-only]\n\
         arch-lint layering --fsl <path>\n\
         arch-lint default-feature-lib --fsl <path>\n\
         arch-lint fault-helpers --fsl <path> --base <revision>\n\
         arch-lint qualified-core --fsl <path>\n\
         arch-lint trusted-base --fsl <path>\n\
         arch-lint recursion-scan --fsl <path>\n\
         arch-lint crate-split <plan-file> --fsl <path>\n\
         arch-lint size-ratchet --fsl <path>\n\
         arch-lint size-ratchet --root <path> --baseline <file>\n\
         arch-lint test-binary-size --fsl <path> [--list | --files]\n\
         arch-lint panic-ratchet --fsl <path> [--snapshot]\n\
         arch-lint duplicate-limits --fsl <path>\n\
         arch-lint public-surface --fsl <path> [--snapshot]\n\
         arch-lint discarded-error-ratchet --fsl <path>\n\
         arch-lint debug-text --fsl <path>\n\
         arch-lint trace-ids --fsl <path>\n\
         arch-lint route-lint --fsl <path>\n\
         arch-lint limit-literals --fsl <path>\n\
         arch-lint string-edge --fsl <path>\n\
         arch-lint string-errors --fsl <path>\n\
         arch-lint read-errors --fsl <path>\n\
         arch-lint import-graph --fsl <path>\n\
         arch-lint evaluator-imports --fsl <path>\n\
         arch-lint checker-wire-imports --fsl <path>\n\
         arch-lint checked-input --fsl <path>\n\
         arch-lint canonical-types --fsl <path>\n\
         arch-lint guards --fsl <path> [--rules all|static|<name>[,<name>...]] [--ir <path> --rt <path> --cg <path>] [--base <revision>]\n\
         arch-lint guards-slow --fsl <path> [--rules all|static|<name>[,<name>...]] [--ir <path> --rt <path> --cg <path>] [--base <revision>]\n\
         arch-lint default-feature-lib --fsl <path> [-j <jobs>]\n\
         arch-lint package-wire-rules --fsl <path>",
    )
}

fn take_flag(args: &mut Vec<String>, name: &str) -> Result<Option<String>> {
    let Some(index) = args.iter().position(|arg| arg == name) else {
        return Ok(None);
    };
    if index + 1 >= args.len() {
        return Err(usage());
    }
    args.remove(index);
    Ok(Some(args.remove(index)))
}

fn take_bool(args: &mut Vec<String>, name: &str) -> bool {
    match args.iter().position(|arg| arg == name) {
        Some(index) => {
            args.remove(index);
            true
        }
        None => false,
    }
}

#[implements("FR-059-AC-22")]
fn take_jobs(args: &mut Vec<String>) -> Result<Option<usize>> {
    let short = args.iter().position(|arg| arg == "-j");
    let long = args.iter().position(|arg| arg == "--jobs");
    if short.is_some() && long.is_some() {
        return Err(usage());
    }
    let Some(index) = short.or(long) else {
        return Ok(None);
    };
    if index + 1 >= args.len() {
        return Err(usage());
    }
    let value = args.remove(index + 1);
    let flag = args.remove(index);
    let jobs = value.parse::<usize>().map_err(|_| usage())?;
    if jobs == 0 || !matches!(flag.as_str(), "-j" | "--jobs") {
        return Err(usage());
    }
    Ok(Some(jobs))
}

fn require(args: &mut Vec<String>, name: &str) -> Result<PathBuf> {
    take_flag(args, name)?.map(PathBuf::from).ok_or_else(usage)
}

fn run_direction(mut args: Vec<String>) -> Result<(String, bool)> {
    let fsl = require(&mut args, "--fsl")?;
    let ir = require(&mut args, "--ir")?;
    let rt = require(&mut args, "--rt")?;
    let cg = require(&mut args, "--cg")?;
    if !args.is_empty() {
        return Err(usage());
    }
    let mut edges = Vec::new();
    for root in [&fsl, &ir, &rt, &cg] {
        edges.extend(metadata::edges_for_manifest(&root.join("Cargo.toml"))?);
    }
    let mut construct_edges = Vec::new();
    for root in [&fsl, &ir, &rt, &cg] {
        construct_edges.extend(metadata::construct_edges_for_manifest(
            &root.join("Cargo.toml"),
        )?);
    }
    let construct = graph::construct_violations(&construct_edges);
    let mut summary = String::new();
    summary.push_str("FR-059 backend direction check (ADR-011 FB-05/FB-11)\n");
    let report = graph::check(&edges);
    if construct.is_empty() {
        summary.push_str(
            "  FB-05 construct: PASS (no backend enables `filament-checked/construct`)\n",
        );
    } else {
        summary.push_str("  FB-05 construct: FAIL\n");
        for violation in &construct {
            summary.push_str(&format!(
                "    {} enables `filament-checked/construct` (via {})\n",
                violation.from, violation.via_crate
            ));
        }
    }
    if report.fb05.is_empty() {
        summary.push_str("  FB-05: PASS (no unapproved edge into FSL)\n");
    } else {
        summary.push_str("  FB-05: FAIL\n");
        for violation in &report.fb05 {
            summary.push_str(&format!(
                "    {} -> {} ({}, via {})\n",
                violation.edge.from,
                violation.edge.to,
                violation.edge.kind.as_str(),
                violation.edge.via_crate
            ));
        }
    }
    if report.fb11.is_empty() {
        summary.push_str("  FB-11: PASS (no cycle among FSL/IR/RT/CG)\n");
    } else {
        summary.push_str("  FB-11: FAIL\n");
        for cycle in &report.fb11 {
            let path: Vec<String> = cycle.path.iter().map(ToString::to_string).collect();
            summary.push_str(&format!("    {}\n", path.join(" -> ")));
        }
    }
    Ok((summary, report.is_clean() && construct.is_empty()))
}

/// `--fsl-only` runs every rule whose scan root is FSL's own tree (T12-G
/// and FR-100-AC-8) and skips the rules that scan the CG tree
/// (T12-A), reporting each as skipped, so `make ci` can gate the FSL rules
/// without a CG checkout. Without it, a missing `--cg` is a usage error.
fn run_api_surface(mut args: Vec<String>) -> Result<(String, bool)> {
    let fsl = require(&mut args, "--fsl")?;
    let cg = take_flag(&mut args, "--cg")?.map(PathBuf::from);
    let fsl_only = take_bool(&mut args, "--fsl-only");
    if !args.is_empty() || (fsl_only && cg.is_some()) {
        return Err(usage());
    }
    api_surface::assert_is_fsl_root(&fsl)?;
    let mut summary = String::new();
    summary.push_str("FR-060 API-surface check (ADR-011 T-12)\n");
    summary.push_str(
        "  Note: T12-G matches source tokens and parsed paths in shipped code: comments, \
         string literals and `#[cfg(test)]` items are excluded, and each site's enclosing \
         function is named. T12-A's call patterns \
         are a textual scan of the CG tree, so a match inside a comment or string literal \
         is reported; its forbidden module `fsl_replay::spine` is found by parsing `use` \
         trees and paths, through crate aliases and glob imports. No rule resolves a `use ... as` rename of the constructor's type -- a stated \
         limitation of this check, not a silent gap.\n",
    );
    let mut all_passed = true;
    // Flags a rule needed but was not given. Every rule is still evaluated,
    // so one rule's missing input never hides the others' results; the run
    // then fails as a usage error with the full report attached.
    let mut missing_flags: Vec<&'static str> = Vec::new();
    for rule in api_surface::RULES {
        let scan_root = match rule.role {
            api_surface::Role::Fsl => Some(fsl.as_path()),
            api_surface::Role::Cg => cg.as_deref(),
        };
        let outcome = api_surface::evaluate(rule, &fsl, scan_root)?;
        if fsl_only && rule.role == api_surface::Role::Cg {
            summary.push_str(&format!(
                "  {} [{}]: SKIPPED -- --fsl-only runs the rules over FSL's own tree only\n",
                outcome.rule_id, rule.description
            ));
            continue;
        }
        let passed = outcome.passed();
        all_passed &= passed;
        match &outcome.status {
            api_surface::RuleStatus::Pending(reason) => {
                summary.push_str(&format!(
                    "  {} [{}]: PENDING -- {reason}\n",
                    outcome.rule_id, rule.description
                ));
            }
            api_surface::RuleStatus::NeedsRoot(role) => {
                let flag = role.flag_name();
                summary.push_str(&format!(
                    "  {} [{}]: NOT EVALUATED -- its target exists; pass {flag} to give it a \
                     tree to scan\n",
                    outcome.rule_id, rule.description
                ));
                if !missing_flags.contains(&flag) {
                    missing_flags.push(flag);
                }
            }
            api_surface::RuleStatus::Live if passed => {
                summary.push_str(&format!(
                    "  {} [{}]: PASS\n",
                    outcome.rule_id, rule.description
                ));
            }
            api_surface::RuleStatus::Live => {
                summary.push_str(&format!(
                    "  {} [{}]: FAIL\n",
                    outcome.rule_id, rule.description
                ));
                for site in &outcome.violations {
                    summary.push_str(&format!(
                        "    {}:{} (module {}{})\n",
                        site.file.display(),
                        site.line,
                        site.module,
                        if site.function.is_empty() {
                            String::new()
                        } else {
                            format!(", fn {}", site.function)
                        }
                    ));
                }
            }
        }
        if let Some(note) = rule.scope_note {
            summary.push_str(&format!("    (not evaluated for every role: {note})\n"));
        }
    }
    // FR-100-AC-8 (TC-452 step 3): the facade's own public surface, scanned
    // for a forbidden *callee* (no `fsl_replay::spine` public item, and no
    // `fsl_replay` re-export, names a `fsl_eval` path) -- the opposite
    // direction from the `RULES` above, which each name a disallowed
    // *caller* of one of FSL's own constructors, so it is evaluated
    // separately rather than as one more `Rule` entry.
    let fsl_replay_src = fsl.join("fsl-replay/src");
    if fsl_replay_src.join("spine.rs").is_file()
        || fsl.join("fsl-replay-spine/src/spine.rs").is_file()
    {
        let findings = api_surface::spine_surface_fsl_eval_findings(&fsl_replay_src)?;
        if findings.is_empty() {
            summary.push_str("  FR-100-AC-8 [fsl_replay::spine names no fsl_eval path]: PASS\n");
        } else {
            all_passed = false;
            summary.push_str("  FR-100-AC-8 [fsl_replay::spine names no fsl_eval path]: FAIL\n");
            for finding in &findings {
                summary.push_str(&format!("    {finding}\n"));
            }
        }
    } else {
        summary.push_str(
            "  FR-100-AC-8 [fsl_replay::spine names no fsl_eval path]: NOT EVALUATED -- \
             the replay spine is absent from the --fsl tree\n",
        );
    }
    if !missing_flags.is_empty() {
        return Err(Error::new(
            Code::Usage,
            format!(
                "{summary}missing input: pass {} to evaluate every rule",
                missing_flags.join(" and ")
            ),
        ));
    }
    Ok((summary, all_passed))
}

#[implements("FR-284-AC-1", "FR-284-AC-4")]
fn run_qualified_core(mut args: Vec<String>) -> Result<(String, bool)> {
    let fsl = require(&mut args, "--fsl")?;
    if !args.is_empty() {
        return Err(usage());
    }
    let policy = layering::Policy::load(&fsl)?;
    let direction =
        qualified_core::check_direction(&qualified_core::workspace_graph(&fsl)?, &policy)?;
    let ambient = qualified_core::scan_ambient(&fsl, &policy)?;
    let (mut report, mut passed) = qualified_core::report(&fsl, &direction, &ambient);
    let reference = reference_base::scan(&fsl)?;
    if reference.is_empty() {
        report.push_str("  FR-1051-AC-18 [definitional reference isolation]: PASS\n");
    } else {
        passed = false;
        report.push_str("  FR-1051-AC-18 [definitional reference isolation]: FAIL\n");
        for finding in reference {
            report.push_str(&format!(
                "    {}:{} names {}\n",
                finding.file.display(),
                finding.line,
                finding.construct
            ));
        }
    }
    let reach = reference_base::scan_reach(&fsl)?;
    if reach.is_empty() {
        report.push_str(
            "  FR-1051-AC-45 [definitional reference reachable from dev-dependencies only]: PASS\n",
        );
    } else {
        passed = false;
        report.push_str(
            "  FR-1051-AC-45 [definitional reference reachable from dev-dependencies only]: FAIL\n",
        );
        for finding in reach {
            report.push_str(&format!(
                "    {} names fsl-definitional-reference under [{}]\n",
                finding.manifest.display(),
                finding.table
            ));
        }
    }
    Ok((report, passed))
}

fn run_trusted_base(mut args: Vec<String>) -> Result<(String, bool)> {
    let fsl = require(&mut args, "--fsl")?;
    if !args.is_empty() {
        return Err(usage());
    }
    api_surface::assert_is_fsl_root(&fsl)?;
    let outcome = trusted_base::check(&fsl, &trusted_base::data::FSL)?;
    Ok((outcome.report(), outcome.passed()))
}

#[implements("FR-059-AC-12", "FR-059-AC-17")]
fn run(arguments: &[OsString]) -> Result<(String, bool)> {
    let mut args: Vec<String> = arguments
        .iter()
        .map(|arg| arg.to_str().map(str::to_owned))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(usage)?;
    if args.is_empty() {
        return Err(usage());
    }
    let mode = args.remove(0);
    match mode.as_str() {
        "guards" => run_guards(args, false),
        "guards-slow" => run_guards(args, true),
        "trace-ids" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::trace_ids::check(&root).map_err(|error| match error {
                arch_lint::trace_ids::ScanError::Io { path, source } => Error::io(&path, source),
                arch_lint::trace_ids::ScanError::Model(message) => {
                    Error::new(Code::InvalidMetadata, message)
                }
                arch_lint::trace_ids::ScanError::Source(message) => {
                    Error::new(Code::SourceParse, message)
                }
                arch_lint::trace_ids::ScanError::Dangling { .. } => {
                    unreachable!("check reports findings in its pass flag, not as an error")
                }
            })
        }
        "public-surface" => run_public_surface(args),
        "route-lint" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::route_lint::check(&root).map_err(|error| match error {
                arch_lint::route_lint::ScanError::Io { path, source } => Error::io(&path, source),
                arch_lint::route_lint::ScanError::Parse { path, source } => {
                    Error::source_parse(&path, source)
                }
                arch_lint::route_lint::ScanError::Findings { .. } => {
                    unreachable!("check reports findings in its pass flag, not as an error")
                }
            })
        }
        "limit-literals" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::limit_literals::check(&root).map_err(|error| match error {
                arch_lint::limit_literals::ScanError::Io { path, source } => {
                    Error::io(&path, source)
                }
                arch_lint::limit_literals::ScanError::Parse { path, source } => {
                    Error::source_parse(&path, source)
                }
                arch_lint::limit_literals::ScanError::Findings { .. } => {
                    unreachable!("check reports findings in its pass flag, not as an error")
                }
            })
        }
        "string-edge" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            match arch_lint::string_edge::run(&root) {
                Ok(summary) => Ok((summary, true)),
                Err(arch_lint::string_edge::ScanError::Findings(summary)) => Ok((summary, false)),
                Err(arch_lint::string_edge::ScanError::Scanner(error)) => {
                    Err(Error::new(Code::Io, error.to_string()))
                }
            }
        }
        "string-errors" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::string_errors::run(&root)
        }
        "read-errors" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::read_errors::run(&root)
        }
        "import-graph" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::import_graph::run(&root).map_err(|error| match error {
                arch_lint::import_graph::ScanError::Io { path, source } => Error::io(&path, source),
                arch_lint::import_graph::ScanError::Parse { path, source } => {
                    Error::source_parse(&path, source)
                }
            })
        }
        "evaluator-imports" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::evaluator_imports::run(&root)
        }
        "checker-wire-imports" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::checker_wire_imports::run(&root)
        }
        "checked-input" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            match arch_lint::checked_input::run(&root) {
                Ok(report) => Ok((report, true)),
                Err(error) => Err(error),
            }
        }
        "canonical-types" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::canonical_types::run(&root)
                .map(|report| (report, true))
                .map_err(|error| Error::new(error.code(), error.to_string()))
        }
        "direction" => run_direction(args),
        "size-ratchet" if args.iter().any(|arg| arg == "--root") => run_root_size_ratchet(args),
        "api-surface" => run_api_surface(args),
        "default-feature-lib" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            let jobs = take_jobs(&mut args)?.unwrap_or(1);
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::default_feature_lib::run(&root, jobs)
        }
        "layering" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            run_layering(&root)
        }
        "qualified-core" => run_qualified_core(args),
        "trusted-base" => run_trusted_base(args),
        "fault-helpers" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            let base = take_flag(&mut args, "--base")?.ok_or_else(usage)?;
            if !args.is_empty() {
                return Err(usage());
            }
            fault_helpers::run(&root, &base)
        }
        "crate-split" => {
            let mut args = args;
            let plan = args.first().map(PathBuf::from).ok_or_else(usage)?;
            args.remove(0);
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            crate_split::run(&root, &plan)
        }
        "recursion-scan" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            recursion_scan::run(&root).map(|report| (report, true))
        }
        "package-wire-rules" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            package_wire_rules::run(&root)
        }
        "size-ratchet" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::size_ratchet::run(&root)
                .map(|report| (report, true))
                .map_err(|message| Error::new(Code::SizeRatchet, message))
        }
        "test-binary-size" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            let list = take_bool(&mut args, "--list");
            let files = take_bool(&mut args, "--files");
            if !args.is_empty() {
                return Err(usage());
            }
            if files {
                let mut report = String::new();
                for binary in arch_lint::test_binary_size::measure(&root)
                    .map_err(|message| Error::new(Code::SizeRatchet, message))?
                {
                    for path in &binary.paths {
                        report
                            .push_str(&format!("{}::{}\t{path}\n", binary.package, binary.target));
                    }
                }
                return Ok((report, true));
            }
            if list {
                let mut report = String::new();
                for binary in arch_lint::test_binary_size::measure(&root)
                    .map_err(|message| Error::new(Code::SizeRatchet, message))?
                {
                    report.push_str(&format!(
                        "{}::{}\t{}\t{}\t{}\n",
                        binary.package, binary.target, binary.lines, binary.files, binary.root
                    ));
                }
                return Ok((report, true));
            }
            arch_lint::test_binary_size::run(&root)
                .map(|report| (report, true))
                .map_err(|message| Error::new(Code::SizeRatchet, message))
        }
        "panic-ratchet" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            let snapshot = take_bool(&mut args, "--snapshot");
            if !args.is_empty() {
                return Err(usage());
            }
            let scan = || {
                if snapshot {
                    panic_ratchet::baseline_snapshot(&root)
                } else {
                    panic_ratchet::run(&root)
                }
            };
            let result = if arch_lint::workspace::has_shared_index(&root) {
                scan()
            } else {
                arch_lint::workspace::with_shared_walk(&root, |_| scan())
                    .map_err(|error| Error::new(Code::SourceParse, error.to_string()))?
            };
            result
                .map(|report| (report, true))
                .map_err(|message| Error::new(Code::PanicRatchet, message))
        }
        "discarded-error-ratchet" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::discarded_error_ratchet::run(&root)
                .map_err(|message| Error::new(Code::SizeRatchet, message))
        }
        "debug-text" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::debug_text::run(&root)
                .map_err(|message| Error::new(Code::SizeRatchet, message))
        }
        "duplicate-limits" => {
            let mut args = args;
            let root = require(&mut args, "--fsl")?;
            if !args.is_empty() {
                return Err(usage());
            }
            let check = || arch_lint::duplicate_limits::run(&root);
            let (report, passed) = if arch_lint::workspace::has_shared_index(&root) {
                check().map_err(|error| Error::new(Code::DuplicateLimits, error.to_string()))?
            } else {
                arch_lint::workspace::with_shared_walk(&root, |_| check())
                    .map_err(|error| Error::new(Code::SourceParse, error.to_string()))?
                    .map_err(|error| Error::new(Code::DuplicateLimits, error.to_string()))?
            };
            Ok((report, passed))
        }
        _ => Err(usage()),
    }
}

/// The size ratchet over another repository and its baseline rows.
#[implements("NFR-146-AC-1")]
fn run_root_size_ratchet(mut args: Vec<String>) -> Result<(String, bool)> {
    let root = require(&mut args, "--root")?;
    let path = require(&mut args, "--baseline")?;
    if !args.is_empty() {
        return Err(usage());
    }
    let baseline = std::fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
    arch_lint::size_ratchet::run_with_baseline(&root, &baseline)
        .map(|report| (report, true))
        .map_err(|message| Error::new(Code::SizeRatchet, message))
}

#[implements("FR-060-AC-11")]
fn run_public_surface(mut args: Vec<String>) -> Result<(String, bool)> {
    let root = require(&mut args, "--fsl")?;
    let snapshot = take_bool(&mut args, "--snapshot");
    if !args.is_empty() {
        return Err(usage());
    }
    if snapshot {
        let snapshot = arch_lint::public_surface::baseline_snapshot(&root)
            .map_err(|message| Error::new(Code::SourceParse, message))?;
        return Ok((snapshot.contents, true));
    }
    arch_lint::public_surface::check(&root)
        .map_err(|message| Error::new(Code::InvalidMetadata, message))
}

#[implements("FR-059-AC-20")]
fn run_layering(root: &Path) -> Result<(String, bool)> {
    let policy = layering::Policy::load(root)?;
    let (mut report, mut passed) = layering::run(root)?;
    for rule in policy.module_rules() {
        let counts = crate_split::direction_counts(root, Path::new(&rule.plan))?;
        report.push_str(&format!(
            "module direction {}: upward {}; sideways {}\n",
            rule.name, counts.upward, counts.sideways
        ));
        for (label, found, ratchet) in [
            ("upward", counts.upward, rule.upward),
            ("sideways", counts.sideways, rule.sideways),
        ] {
            if found > ratchet {
                passed = false;
                report.push_str(&format!(
                    "  FAIL {} {label}: {found} above ratchet {ratchet}\n",
                    rule.name
                ));
            } else if found < ratchet {
                report.push_str(&format!(
                    "  {} {label}: {found} is below ratchet {ratchet}; lower the module rule in spec/architecture/layering.toml\n",
                    rule.name
                ));
            }
        }
    }
    Ok((report, passed))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GuardExecution {
    NoCargo,
    CargoMetadata,
}

#[derive(Clone, Debug)]
struct GuardCommand {
    name: String,
    args: Vec<String>,
    execution: GuardExecution,
    slow: bool,
}

fn guard_command(
    name: &str,
    args: Vec<String>,
    execution: GuardExecution,
    slow: bool,
) -> GuardCommand {
    GuardCommand {
        name: name.to_owned(),
        args,
        execution,
        slow,
    }
}

#[implements("FR-064-AC-16")]
fn select_guard_commands(
    commands: Vec<GuardCommand>,
    selection: Option<&str>,
    slow: bool,
) -> Result<Vec<GuardCommand>> {
    let selection = selection.unwrap_or("all");
    if selection == "all" {
        return Ok(commands
            .into_iter()
            .filter(|rule| rule.slow == slow)
            .collect());
    }
    if selection == "static" {
        return Ok(commands
            .into_iter()
            .filter(|rule| rule.slow == slow && rule.execution == GuardExecution::NoCargo)
            .collect());
    }
    if selection == "default-feature-lib" {
        return Err(Error::new(
            Code::Usage,
            "default-feature-lib is a separate compile command; invoke `arch-lint default-feature-lib --fsl <path> -j <jobs>`",
        ));
    }

    let requested = selection
        .split(',')
        .map(str::trim)
        .filter(|name| !name.is_empty())
        .collect::<std::collections::BTreeSet<_>>();
    if requested.is_empty() {
        return Err(usage());
    }
    let available = commands
        .iter()
        .filter(|rule| rule.slow == slow)
        .map(|rule| rule.name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    if requested.iter().any(|name| !available.contains(name)) {
        return Err(Error::new(
            Code::Usage,
            format!(
                "unknown {} guard in `--rules {selection}`; use `static`, `all`, or a comma-separated list of rule names",
                if slow { "slow" } else { "fast" }
            ),
        ));
    }
    Ok(commands
        .into_iter()
        .filter(|rule| rule.slow == slow && requested.contains(rule.name.as_str()))
        .collect())
}

#[implements("FR-064-AC-16")]
fn execute_guard_commands<W, F>(
    commands: &[GuardCommand],
    output: &mut W,
    mut execute: F,
) -> Result<(bool, Option<Code>)>
where
    W: Write,
    F: FnMut(&GuardCommand) -> Result<(String, bool)>,
{
    let mut passed = true;
    let mut failure_code: Option<(Code, u8)> = None;
    for command in commands {
        let started = std::time::Instant::now();
        let outcome = execute(command);
        let elapsed = started.elapsed();
        writeln!(
            output,
            "GUARD-TIME {} {:.3}s",
            command.name,
            elapsed.as_secs_f64()
        )
        .and_then(|()| match outcome {
            Ok((summary, check_passed)) => {
                passed &= check_passed;
                write!(output, "{summary}")?;
                if !summary.ends_with('\n') {
                    writeln!(output)?;
                }
                Ok(())
            }
            Err(error) => {
                passed = false;
                writeln!(output, "{error}")?;
                let exit_code = error.exit_code();
                if failure_code.is_none_or(|(_, current)| exit_code > current) {
                    failure_code = Some((error.code, exit_code));
                }
                Ok(())
            }
        })
        .map_err(|error| Error::new(Code::Io, error.to_string()))?;
        output
            .flush()
            .map_err(|error| Error::new(Code::Io, error.to_string()))?;
    }
    Ok((passed, failure_code.map(|(code, _)| code)))
}

#[implements("FR-064-AC-16")]
fn build_guard_commands(
    fsl: &str,
    backend_roots: Option<(&str, &str, &str)>,
    base: Option<&str>,
) -> Vec<GuardCommand> {
    let mut commands: Vec<GuardCommand> = Vec::new();
    if let Some((ir, rt, cg)) = backend_roots {
        commands.push(guard_command(
            "direction",
            vec![
                "direction".to_owned(),
                "--fsl".to_owned(),
                fsl.to_owned(),
                "--ir".to_owned(),
                ir.to_owned(),
                "--rt".to_owned(),
                rt.to_owned(),
                "--cg".to_owned(),
                cg.to_owned(),
            ],
            GuardExecution::CargoMetadata,
            false,
        ));
    }
    let fsl_args = || vec!["--fsl".to_owned(), fsl.to_owned()];
    let mut push = |name: &str, execution: GuardExecution, slow: bool, mut args: Vec<String>| {
        args.insert(0, name.to_owned());
        commands.push(guard_command(name, args, execution, slow));
    };
    push(
        "api-surface",
        GuardExecution::NoCargo,
        true,
        vec!["--fsl".to_owned(), fsl.to_owned(), "--fsl-only".to_owned()],
    );
    push("layering", GuardExecution::CargoMetadata, false, fsl_args());
    push(
        "qualified-core",
        GuardExecution::CargoMetadata,
        false,
        fsl_args(),
    );
    push(
        "trusted-base",
        GuardExecution::CargoMetadata,
        true,
        fsl_args(),
    );
    push(
        "crate-split",
        GuardExecution::NoCargo,
        false,
        vec![
            "spec/architecture/replay-split.toml".to_owned(),
            "--fsl".to_owned(),
            fsl.to_owned(),
        ],
    );
    push(
        "package-wire-rules",
        GuardExecution::NoCargo,
        false,
        fsl_args(),
    );
    push("size-ratchet", GuardExecution::NoCargo, true, fsl_args());
    push(
        "test-binary-size",
        GuardExecution::CargoMetadata,
        true,
        fsl_args(),
    );
    push("panic-ratchet", GuardExecution::NoCargo, false, fsl_args());
    push(
        "duplicate-limits",
        GuardExecution::NoCargo,
        false,
        fsl_args(),
    );
    push("public-surface", GuardExecution::NoCargo, true, fsl_args());
    push(
        "discarded-error-ratchet",
        GuardExecution::CargoMetadata,
        true,
        fsl_args(),
    );
    push(
        "debug-text",
        GuardExecution::CargoMetadata,
        true,
        fsl_args(),
    );
    push("trace-ids", GuardExecution::NoCargo, false, fsl_args());
    push("route-lint", GuardExecution::NoCargo, false, fsl_args());
    push("limit-literals", GuardExecution::NoCargo, false, fsl_args());
    push("string-edge", GuardExecution::NoCargo, false, fsl_args());
    push(
        "string-errors",
        GuardExecution::CargoMetadata,
        false,
        fsl_args(),
    );
    push(
        "read-errors",
        GuardExecution::CargoMetadata,
        false,
        fsl_args(),
    );
    push("import-graph", GuardExecution::NoCargo, false, fsl_args());
    push(
        "evaluator-imports",
        GuardExecution::NoCargo,
        false,
        fsl_args(),
    );
    push(
        "checker-wire-imports",
        GuardExecution::NoCargo,
        false,
        fsl_args(),
    );
    if let Some(base) = base {
        push(
            "fault-helpers",
            GuardExecution::NoCargo,
            false,
            vec![
                "--fsl".to_owned(),
                fsl.to_owned(),
                "--base".to_owned(),
                base.to_owned(),
            ],
        );
    }
    commands
}

#[implements("FR-064-AC-16")]
fn run_guards_to<W: Write>(
    mut args: Vec<String>,
    slow: bool,
    output: &mut W,
) -> Result<(bool, Option<Code>)> {
    let fsl = require(&mut args, "--fsl")?;
    let ir = take_flag(&mut args, "--ir")?;
    let rt = take_flag(&mut args, "--rt")?;
    let cg = take_flag(&mut args, "--cg")?;
    let base = take_flag(&mut args, "--base")?;
    let selection = take_flag(&mut args, "--rules")?;
    if ir.is_some() != rt.is_some() || ir.is_some() != cg.is_some() {
        return Err(usage());
    }
    if !args.is_empty() {
        return Err(usage());
    }
    let fsl = fsl.display().to_string();
    let backend_roots = match (ir, rt, cg) {
        (Some(ir), Some(rt), Some(cg)) => Some((ir, rt, cg)),
        _ => None,
    };
    let commands = build_guard_commands(
        &fsl,
        backend_roots
            .as_ref()
            .map(|(ir, rt, cg)| (ir.as_str(), rt.as_str(), cg.as_str())),
        base.as_deref(),
    );
    let commands = select_guard_commands(commands, selection.as_deref(), slow)?;
    let shared_index = arch_lint::workspace::build_index(PathBuf::from(&fsl).as_path())?;
    execute_guard_commands(&commands, output, |command| {
        let arguments = command.args.iter().map(OsString::from).collect::<Vec<_>>();
        arch_lint::workspace::with_index(Rc::clone(&shared_index), || run(&arguments))
    })
}

#[implements("FR-064-AC-16")]
fn run_guards(args: Vec<String>, slow: bool) -> Result<(String, bool)> {
    let mut report = Vec::new();
    let (passed, failure_code) = run_guards_to(args, slow, &mut report)?;
    let report = String::from_utf8_lossy(&report).into_owned();
    if let Some(code) = failure_code {
        Err(Error::new(code, report))
    } else {
        Ok((report, passed))
    }
}

#[implements("FR-064-AC-16")]
fn run_guard_cli(arguments: &[OsString]) -> Option<ExitCode> {
    let mode = arguments.first()?.to_str()?;
    let slow = match mode {
        "guards" => false,
        "guards-slow" => true,
        _ => return None,
    };
    let args = arguments
        .iter()
        .skip(1)
        .map(|arg| arg.to_str().map(str::to_owned))
        .collect::<Option<Vec<_>>>();
    let mut output = io::stdout().lock();
    let result = args.map_or_else(
        || Err(usage()),
        |args| run_guards_to(args, slow, &mut output),
    );
    match result {
        Ok((_, Some(code))) => Some(ExitCode::from(Error::new(code, "").exit_code())),
        Ok((passed, None)) => Some(if passed {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        }),
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "{error}");
            Some(ExitCode::from(error.exit_code()))
        }
    }
}

fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if let Some(exit) = run_guard_cli(&arguments) {
        return exit;
    }
    match run(&arguments) {
        Ok((summary, passed)) => {
            if let Err(error) = writeln!(io::stdout().lock(), "{summary}") {
                let _ = writeln!(io::stderr().lock(), "io: cannot write report: {error}");
                return ExitCode::from(3);
            }
            if passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "{error}");
            ExitCode::from(error.exit_code())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::{cell::RefCell, fs, io, path::Path, rc::Rc};

    struct FlushRecordingWriter {
        events: Rc<RefCell<Vec<String>>>,
        bytes: Vec<u8>,
    }

    impl Write for FlushRecordingWriter {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.bytes.extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            self.events.borrow_mut().push("flush".to_owned());
            Ok(())
        }
    }

    #[trace("FR-064-AC-16")]
    #[test]
    fn static_selection_dispatches_no_cargo_class_rules() {
        for slow in [false, true] {
            let commands = build_guard_commands("/workspace", None, None);
            let selected = select_guard_commands(commands, Some("static"), slow)
                .expect("the static preset is valid");
            assert!(!selected.is_empty());
            assert!(selected
                .iter()
                .all(|command| command.execution == GuardExecution::NoCargo));
            if slow {
                for excluded in [
                    "test-binary-size",
                    "trusted-base",
                    "discarded-error-ratchet",
                ] {
                    assert!(!selected.iter().any(|command| command.name == excluded));
                }
                assert!(selected.iter().any(|command| command.name == "api-surface"));
            } else {
                assert!(selected.iter().any(|command| command.name == "string-edge"));
            }

            let mut cargo_started = false;
            let mut output = Vec::new();
            let (passed, failure) = execute_guard_commands(&selected, &mut output, |command| {
                cargo_started |= command.execution == GuardExecution::CargoMetadata;
                Ok(("PASS\n".to_owned(), true))
            })
            .expect("the injected guard dispatcher completes");
            assert!(passed);
            assert_eq!(failure, None);
            assert!(!cargo_started, "static selection dispatched Cargo metadata");
        }
    }

    #[trace("FR-064-AC-16")]
    #[test]
    fn slow_metadata_rules_remain_available_to_all_and_named_selections() {
        let all = select_guard_commands(
            build_guard_commands("/workspace", None, None),
            Some("all"),
            true,
        )
        .expect("the slow all preset is valid");
        for name in ["trusted-base", "discarded-error-ratchet", "debug-text"] {
            assert!(all.iter().any(|command| command.name == name
                && command.execution == GuardExecution::CargoMetadata));
        }

        let named = select_guard_commands(
            build_guard_commands("/workspace", None, None),
            Some("trusted-base,discarded-error-ratchet,debug-text"),
            true,
        )
        .expect("the two slow named rules are valid");
        assert_eq!(
            named
                .iter()
                .map(|command| command.name.as_str())
                .collect::<Vec<_>>(),
            ["trusted-base", "discarded-error-ratchet", "debug-text"]
        );
        assert!(named
            .iter()
            .all(|command| command.execution == GuardExecution::CargoMetadata));
    }

    #[trace("FR-064-AC-16")]
    #[test]
    fn each_guard_result_is_flushed_before_the_next_rule_starts() {
        let events = Rc::new(RefCell::new(Vec::new()));
        let commands = ["first", "second"].map(|name| GuardCommand {
            name: name.to_owned(),
            args: vec![name.to_owned()],
            execution: GuardExecution::NoCargo,
            slow: false,
        });
        let mut writer = FlushRecordingWriter {
            events: Rc::clone(&events),
            bytes: Vec::new(),
        };
        let (passed, failure) = execute_guard_commands(&commands, &mut writer, |command| {
            events.borrow_mut().push(format!("start:{}", command.name));
            Ok(("PASS\n".to_owned(), true))
        })
        .expect("the two guards complete");
        assert!(passed);
        assert_eq!(failure, None);
        assert_eq!(
            *events.borrow(),
            ["start:first", "flush", "start:second", "flush"]
        );
        assert!(String::from_utf8(writer.bytes)
            .expect("guard output is UTF-8")
            .contains("GUARD-TIME second"));
    }

    #[test]
    #[trace("FR-060-AC-11")]
    fn public_surface_retired_refreeze_refuses_growth_and_substitution() {
        for source in [
            "pub struct Original; pub struct Fresh;",
            "pub struct Replacement;",
        ] {
            let root = tempfile::tempdir().expect("root");
            write(
                root.path(),
                "Cargo.toml",
                "[workspace]\nmembers=[\"provider\"]\nresolver=\"2\"\n",
            );
            write(
                root.path(),
                "provider/Cargo.toml",
                "[package]\nname=\"provider\"\nversion=\"0.1.0\"\nedition=\"2021\"\n",
            );
            write(root.path(), "provider/src/lib.rs", source);
            let baseline = "baseline\tprovider\tstruct\tOriginal\n";
            let origin = "origin\tprovider\tstruct\tOriginal\n";
            write(
                root.path(),
                "tools/arch-lint/public-surface.baseline",
                baseline,
            );
            write(root.path(), "tools/arch-lint/public-surface.origin", origin);
            for snapshot in [false, true] {
                let mut args = vec![
                    "--fsl".into(),
                    root.path().to_string_lossy().into_owned(),
                    "--refreeze".into(),
                ];
                if snapshot {
                    args.push("--snapshot".into());
                }
                let error = run_public_surface(args)
                    .expect_err("retired writer cannot reset any inventory");
                assert_eq!(error.code, Code::Usage);
                assert_eq!(
                    fs::read_to_string(root.path().join("tools/arch-lint/public-surface.baseline"))
                        .unwrap(),
                    baseline
                );
                assert_eq!(
                    fs::read_to_string(root.path().join("tools/arch-lint/public-surface.origin"))
                        .unwrap(),
                    origin
                );
            }
        }
    }

    fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    /// tc_arch_lint_api_surface_021 (negative control): with no `--cg`,
    /// T12-A reports that it needs `--cg` and T12-G is
    /// still evaluated -- one rule's missing input does not hide the others'
    /// results. The run fails as a usage error carrying the full report.
    #[trace("TC-157", "FR-060-AC-4")]
    #[test]
    fn tc_arch_lint_api_surface_021_missing_cg_still_runs_fsl_rules() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        write(
            root,
            "Cargo.toml",
            "[package]\nname = \"filament-spec-language\"\nversion = \"0.2.0\"\n",
        );
        for relative in [
            "src",
            "fsl-foundation/src",
            "fsl-cst/src",
            "fsl-source/src",
            "fsl-forms/src",
            "fsl-semantics/src",
            "fsl-semantics-library/src",
            "fsl-semantics-check/src",
            "fsl-package/src",
            "fsl-route/src",
            "fsl-eval/src",
            "fsl-replay-base/src",
            "fsl-replay-spine/src",
            "fsl-replay-certificate-check/src",
            "fsl-replay-engine/src",
            "fsl-replay-clause/src",
            "fsl-replay-settle/src",
            "fsl-replay-outcome/src",
            "fsl-replay-planner/src",
            "fsl-analyze/src",
        ] {
            fs::create_dir_all(root.join(relative)).unwrap();
        }
        write(root, "fsl-replay/src/lib.rs", "pub fn run() {}\n");
        write(
            root,
            "fsl-semantics/src/model/model_query.rs",
            "fn f() {\n    filament_checked::construct::term(k);\n    filament_checked::construct::term(d);\n}\n",
        );

        let arguments: Vec<OsString> = ["api-surface", "--fsl"]
            .into_iter()
            .map(OsString::from)
            .chain([root.as_os_str().to_owned()])
            .collect();
        let error = run(&arguments).unwrap_err();
        assert_eq!(error.code, Code::Usage);
        let report = error.to_string();
        let line_of = |id: &str| {
            report
                .lines()
                .find(|line| line.trim_start().starts_with(&format!("{id} [")))
                .unwrap_or_else(|| panic!("no {id} line in report:\n{report}"))
        };
        assert!(line_of("T12-A").ends_with("pass --cg to give it a tree to scan"));
        assert!(line_of("T12-G").ends_with(": FAIL"), "{report}");
        assert!(report.contains("model_query.rs:2 (module model::model_query, fn f)"));
        assert!(report.contains("model_query.rs:3 (module model::model_query, fn f)"));
        assert!(report.ends_with("missing input: pass --cg to evaluate every rule"));

        // `--fsl-only`: the same tree is no usage error. T12-A is skipped,
        // and the FSL rules still run and fail the check.
        let arguments: Vec<OsString> = ["api-surface", "--fsl-only", "--fsl"]
            .into_iter()
            .map(OsString::from)
            .chain([root.as_os_str().to_owned()])
            .collect();
        let (report, passed) = run(&arguments).unwrap();
        assert!(!passed, "{report}");
        let line_of = |id: &str| {
            report
                .lines()
                .find(|line| line.trim_start().starts_with(&format!("{id} [")))
                .unwrap_or_else(|| panic!("no {id} line in report:\n{report}"))
                .to_owned()
        };
        assert!(line_of("T12-A").contains(": SKIPPED"), "{report}");
        assert!(line_of("T12-G").ends_with(": FAIL"), "{report}");

        // `--fsl-only` with `--cg` is a usage error.
        let arguments: Vec<OsString> = ["api-surface", "--fsl-only", "--cg", "x", "--fsl"]
            .into_iter()
            .map(OsString::from)
            .chain([root.as_os_str().to_owned()])
            .collect();
        assert_eq!(run(&arguments).unwrap_err().code, Code::Usage);
    }
}
