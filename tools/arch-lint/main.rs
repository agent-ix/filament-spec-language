// SPDX-License-Identifier: AGPL-3.0-or-later
//! Static architecture checks over this workspace and its IR, RT and CG
//! consumers.
//!
//! Each subcommand reads its rule data from `spec/architecture/` or from files
//! beside its source; run `arch-lint` with no arguments for the full list.
//! `arch-lint guards` and `arch-lint guards-slow` split the required checks
//! into a fast set and a slow set; each runs its set in one process.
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
    sync::Arc,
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
         arch-lint public-surface --fsl <path> [--snapshot | --refreeze]\n\
         arch-lint discarded-error-ratchet --fsl <path>\n\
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
         arch-lint guards --fsl <path> [--ir <path> --rt <path> --cg <path>] [--base <revision>]\n\
         arch-lint guards-slow --fsl <path> [--ir <path> --rt <path> --cg <path>] [--base <revision>]\n\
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
            if !args.is_empty() {
                return Err(usage());
            }
            arch_lint::default_feature_lib::run(&root)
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
    let refreeze = take_bool(&mut args, "--refreeze");
    if !args.is_empty() || (snapshot && refreeze) {
        return Err(usage());
    }
    if refreeze {
        let summary = arch_lint::public_surface::refreeze(&root)
            .map_err(|message| Error::new(Code::InvalidMetadata, message))?;
        return Ok((format!("public-surface: regenerated baseline and origin from {} canonical unused items ({} test-only, {} no foreign reference)\n", summary.unused, summary.test_only, summary.no_foreign), true));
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

#[implements("FR-064-AC-6")]
fn run_guards(mut args: Vec<String>, slow: bool) -> Result<(String, bool)> {
    let fsl = require(&mut args, "--fsl")?;
    let ir = take_flag(&mut args, "--ir")?;
    let rt = take_flag(&mut args, "--rt")?;
    let cg = take_flag(&mut args, "--cg")?;
    let base = take_flag(&mut args, "--base")?;
    if ir.is_some() != rt.is_some() || ir.is_some() != cg.is_some() {
        return Err(usage());
    }
    if !args.is_empty() {
        return Err(usage());
    }
    let fsl = fsl.display().to_string();
    let shared_index = arch_lint::workspace::build_index(PathBuf::from(&fsl).as_path())?;
    let mut commands: Vec<Vec<String>> = Vec::new();
    if let (Some(ir), Some(rt), Some(cg)) = (ir, rt, cg) {
        let ir = PathBuf::from(ir).display().to_string();
        let rt = PathBuf::from(rt).display().to_string();
        let cg = PathBuf::from(cg).display().to_string();
        commands.push(
            vec![
                "direction",
                "--fsl",
                &fsl,
                "--ir",
                &ir,
                "--rt",
                &rt,
                "--cg",
                &cg,
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        );
    }
    commands.extend([
        vec!["api-surface", "--fsl", &fsl, "--fsl-only"]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["layering", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["default-feature-lib", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["qualified-core", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["trusted-base", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec![
            "crate-split",
            "spec/architecture/replay-split.toml",
            "--fsl",
            &fsl,
        ]
        .into_iter()
        .map(str::to_owned)
        .collect(),
        vec!["package-wire-rules", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["size-ratchet", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["test-binary-size", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["panic-ratchet", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["duplicate-limits", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["public-surface", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["discarded-error-ratchet", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["trace-ids", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["route-lint", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["limit-literals", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["string-edge", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["string-errors", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["read-errors", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["import-graph", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["evaluator-imports", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        vec!["checker-wire-imports", "--fsl", &fsl]
            .into_iter()
            .map(str::to_owned)
            .collect(),
    ]);
    if let Some(base) = base {
        commands.push(
            vec!["fault-helpers", "--fsl", &fsl, "--base", &base]
                .into_iter()
                .map(str::to_owned)
                .collect(),
        );
    }

    const SLOW_GUARDS: [&str; 6] = [
        "api-surface",
        "trusted-base",
        "size-ratchet",
        "test-binary-size",
        "public-surface",
        "discarded-error-ratchet",
    ];
    commands.retain(|command| {
        let is_slow = command
            .first()
            .is_some_and(|name| SLOW_GUARDS.contains(&name.as_str()));
        is_slow == slow
    });

    let outcomes = commands
        .into_iter()
        .map(|command| {
            let name = command.first().cloned().unwrap_or_default();
            let started = std::time::Instant::now();
            let arguments = command.into_iter().map(OsString::from).collect::<Vec<_>>();
            let result =
                arch_lint::workspace::with_index(Arc::clone(&shared_index), || run(&arguments));
            (name, started.elapsed(), result)
        })
        .collect::<Vec<_>>();
    let mut report = String::new();
    let mut passed = true;
    let mut failure_code: Option<(Code, u8)> = None;
    for (name, elapsed, outcome) in outcomes {
        report.push_str(&format!(
            "GUARD-TIME {name} {:.3}s\n",
            elapsed.as_secs_f64()
        ));
        match outcome {
            Ok((summary, check_passed)) => {
                report.push_str(&summary);
                if !summary.ends_with('\n') {
                    report.push('\n');
                }
                passed &= check_passed;
            }
            Err(error) => {
                report.push_str(&error.to_string());
                report.push('\n');
                passed = false;
                let exit_code = error.exit_code();
                if failure_code.is_none_or(|(_, current)| exit_code > current) {
                    failure_code = Some((error.code, exit_code));
                }
            }
        }
    }
    if let Some((code, _)) = failure_code {
        Err(Error::new(code, report))
    } else {
        Ok((report, passed))
    }
}

fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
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
    use std::{fs, path::Path};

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
