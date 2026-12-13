// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL#214 (FR-063): `cargo xtask seam-probe` demonstrates ADR-012 §5.1's S1
//! and S7 seams by building the FSL workspace crates that hold seams under
//! `RUSTFLAGS=--cfg seam_probe` (or `seam_probe_forms` for `fsl-forms`) (three normal builds and eight probe builds,
//! `PROBE_BUILDS` and `NORMAL_BUILDS`) and comparing the `E0004`
//! (non-exhaustive match) locations rustc reports against a checked-in
//! list, exactly as FR-063 requires.
//!
//! **Scope: S1, S2, S3 (partial), S4 (one S4-shaped location plus, now,
//! S4 proper), and S7 (PR #262 review, finding F7; PR #305 review,
//! finding 6; PR #434 review, LOW-4).** FR-063-AC-6 names five categories: S1's
//! stage-participation table and prefix arm, S2, S3, S4. S1 originally
//! had two checked-in `match`es over `FamilyKind` in `src/family/mod.rs` --
//! `catalog_code_prefix`'s prefix arm and `stage_hooks`'s
//! stage-participation table. `stage_hooks` is deleted: its only non-test
//! callers were three `assert_eq!` call sites asserting a hand-written
//! `match`'s own literal result against itself, a fabricated reader
//! manufactured to keep otherwise-dead code alive (see `crate::family`'s
//! module doc in the FSL crate). Deleting the fabricated callers left
//! `stage_hooks` itself with no real reader, so it is gone too, and with it
//! the second S1 seam this tool could check in. Only `catalog_code_prefix`'s
//! prefix arm remains.
//!
//! S2 (the parser's leading-token-kind entry table and the parsed-form-enum
//! check seam) and S3 (the checked-node-enum's evaluator, v2 emitter and
//! requirement-derivation matches) are seams over `LeadingTokenKind`,
//! `ExprNode` and `NodeKind` -- pre-existing, crate-wide enums every
//! `Value` form uses (literals, operators, `let`, `if`, records,
//! collections), not just the two forms #214 migrated (function
//! declaration and application). `ExprNode` and `NodeKind` carry
//! `#[cfg(seam_probe)]` probe variants and a protective arm at every other
//! production `match` site the variant would otherwise break
//! (`fsl-forms::syntax`, `fsl-semantics::check::assemble`,
//! `::checked_dispatch`, `::family`), landing one checked-in location for
//! S2 (`Typer::infer_form`, the check seam) and two for S3 (`Machine::
//! apply`, the evaluator; `Lowering::lower_node`, the identity-lowering
//! pass feeding v2 emission) -- see [`checked_in_locations`]'s own doc for
//! the parser's leading-token-kind table (`fsl-forms::dispatch::dispatch`),
//! which has its own `fsl-forms` probe build. S4 (each family `Cause` enum's
//! `catalog_code()`) now has one demonstration, `CheckCause::code`
//! (FR-062-AC-8, TC-161) -- see that entry in
//! [`checked_in_locations`]'s own doc below.
//!
//! **S7 (#185, ADR-012 §5.1's row: "requirement derivation per
//! family; registry advertisement check; CG `negotiate_*` capability arm").**
//! FSL owns the first two; `#[cfg(seam_probe)]` on
//! `filament_checked::model::capability::Capability` (defined in `capability.rs` itself, which also
//! carries its own match's probe arm and so is not a seam-probe location)
//! makes the match in `fsl-route`'s `advertises_kind` helper `same_kind`
//! (registry advertisement check) non-exhaustive under the probe build. The CG `negotiate_*`
//! arm is filament-contract-codegen#86's own seam, not probed here.
//!
//! This tool's checked-in list therefore covers exactly the one S1 and one
//! S7 location FSL's own code adds, and reports that scope honestly rather
//! than as "AC-6 satisfied."

mod evaluator;

use ix_trace_rs::implements;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use ix_trace_rs::string_edge;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Error, Result};

/// One seam-probe location: a file path (relative to the workspace root, as
/// rustc reports it) and the enclosing item's name -- `Type::method` inside
/// an `impl`, or a bare function name at module scope (PR #262 review,
/// finding F14).
///
/// **Not a bare line number.** An earlier version of this struct keyed on
/// `(file, line)`, matching FR-063's own text loosely enough, but a line
/// number moves whenever anything *above* the checked-in `match` in the
/// same file changes -- adding a doc comment, a new item, a `cargo fmt`
/// reflow -- none of which touch the seam itself. That red-lines `make ci`
/// for a reason unrelated to the seam the probe exists to guard. rustc's
/// `E0004` diagnostic carries a primary span inside the enclosing item, not
/// the item's own identity, so this tool resolves that span to the
/// enclosing function's name itself (via a `syn` walk over the same source
/// file, `enclosing_item_name`) and compares on that instead -- stable
/// against everything except actually moving, renaming or removing the
/// seam.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SeamLocation {
    /// The source file, relative to the workspace root, exactly as rustc's
    /// `E0004` diagnostic reports it.
    pub file: String,
    /// The enclosing item's name -- `Type::method` inside an `impl`, or a
    /// bare function name at module scope.
    pub item: String,
}

/// FR-063-AC-6's S1 and S7 categories, checked in.
///
/// S1: the one `match` over `FamilyKind` in `fsl-semantics-check/src/family/mod.rs` --
/// `catalog_code_prefix`'s prefix arm. `stage_hooks`'s stage-participation
/// table match is deleted (this module's own doc, PR #262 review finding
/// F7), narrowing this list from two locations to one. Exactly one location
/// because that module has exactly one `match` over `FamilyKind` today;
/// adding a second real seam over `FamilyKind` means updating this list in
/// the same change (FR-063-AC-1/AC-2), or `xtask seam-probe` fails.
///
/// S7 (#185): the applicability table's own
/// `capability_applies_to_declaration` match and `fsl-route`'s
/// `advertises_kind` helper `same_kind` (registry advertisement check).
/// `applies_to_declaration` deliberately leaves the
/// `#[cfg(seam_probe)]` variant unhandled, so a kind without an applicability
/// row cannot compile. The other match name was confirmed empirically
/// by running this tool under `--cfg seam_probe` and reading rustc's
/// `E0004` locations: `same_kind` is a bare `fn` nested inside
/// `advertises_kind`'s body, not an `impl` method, so it resolves unqualified.
///
/// FR-090-AC-6 (TC-387): the `ProtocolClause` snapshot cause's
/// `catalog_code()` match over `filament_semantic_value::call::WrongSnapshotCause`, whose
/// `#[cfg(seam_probe)]` variant has an arm only in `WrongSnapshotCause::
/// as_str`. **S4-shaped, not S4 itself (PR #434 review, LOW-4):** the match
/// has the same shape S4 does (a `Cause` enum's `catalog_code()` arm), but
/// `WrongSnapshotCause` is FR-090's own ad hoc snapshot-refusal cause, not a
/// family's `FamilyContract`-associated `Cause` (no family has one yet;
/// `crate::family::outcome`'s own doc). It is checked in as one
/// more real seam location in its own right, but does not itself satisfy
/// FR-063-AC-6's S4 category.
///
/// FR-090-AC-4 (TC-385): the S6a seam's `match` over
/// `fsl-eval`'s `value::expression::s6a::S6aFamilyKind` (`evaluate_declaration`), its
/// `S6aFamilyKind::family` mapping to `FamilyKind`, and the one
/// `match` over `filament_eval::FamilyOutcome` (`ValueFunctionFamily::
/// evaluate`, which passes the evaluator's `FamilyOutcome` back as an
/// `EvalOutcome`). Each enum carries a `#[cfg(seam_probe)]` variant.
///
/// **S2 and S3: the check seam over the parsed form enum, and the
/// checked node enum's evaluator and identity-lowering pass.** `ExprNode`
/// (`fsl-forms::syntax::ExprNode`) and `NodeKind`
/// (`filament_checked::node::NodeKind`) each carry a `#[cfg(seam_probe)]`
/// probe variant now too:
///
/// - S2: `Typer::infer_form` (`fsl-semantics-check/src/check/check/typing.rs`),
///   the check-time dispatch over `ExprNode` that already carried
///   `#[deny(clippy::wildcard_enum_match_arm)]` before this ticket (the
///   FR-063-AC-7 lint, satisfied in advance of the probe variant that makes
///   it a real seam).
/// - S3: `Machine::apply_as` (`fsl-eval/src/value/expression/evaluate.rs`),
///   the evaluator's own exhaustive dispatch over `NodeKind`; and
///   `Lowering::lower_node` (`fsl-semantics-check/src/check/lowering.rs`, also
///   already `#[deny(clippy::wildcard_enum_match_arm)]`), the FR-093
///   identity-lowering pass whose `SemanticNode`/`SemanticTerm` output feeds
///   `fsl-package`'s v2 emission (ADR-012 §5.1 row S3's "v2 emitter").
///
/// **The parser's leading-token-kind table.** ADR-012 §5.1 row
/// S2's `fsl-forms::dispatch::dispatch` `match` over `LeadingTokenKind`
/// lives in `fsl-forms`, below `fsl-semantics`. It has its own cfg,
/// `seam_probe_forms`, which adds `LeadingTokenKind::__SeamProbe` and is set
/// only by `fsl-forms`' own probe build (`PROBE_BUILDS`' first entry), so
/// that seam does not stop the crates above it compiling in the other
/// builds. FR-063-AC-6 has an entry in every category.
///
/// **The replay facade (ADR-013 TK-01):** `fsl-replay`'s `replay`,
/// the executor's `match` over `FamilyOutcome` that settles a replayed
/// outcome. Each family whose S6a result is new widens the facade there.
///
/// **S4 proper (FR-062-AC-8, TC-161):**
/// `fsl-semantics-check/src/check/refusal.rs`'s `CheckCause::code`, the one family
/// `Cause` enum's `catalog_code()`-shaped mapping S4 names, now that
/// `Value`'s function family has a real cause (`CheckCause`) to
/// demonstrate the seam over. `CheckCause`'s `#[cfg(seam_probe)]` variant
/// has an arm only in `CheckCause::cause` (this list's own sibling
/// function, and a `seam_probe_downstream` arm in `code`), the same
/// "arm everywhere but the one checked-in seam" shape
/// `WrongSnapshotCause` and `FamilyKind` already use above. The S4-*shaped*
/// `WrongSnapshotCause` location above is FR-090's own ad hoc cause, not a
/// family's `FamilyContract`-associated one, so it never stood in for this
/// category (see the note above `checked_in_locations`'s
/// `ProtocolClauseSnapshot::catalog_code` entry) -- `CheckCause::code` is
/// what actually closes it.
#[implements("FR-063-AC-6")]
pub fn checked_in_locations() -> BTreeSet<SeamLocation> {
    [
        SeamLocation {
            file: "fsl-semantics-check/src/family/mod.rs".to_owned(),
            item: "FamilyKind::catalog_code_prefix".to_owned(),
        },
        SeamLocation {
            file: "fsl-semantics-check/src/check/refusal.rs".to_owned(),
            item: "CheckCause::code".to_owned(),
        },
        SeamLocation {
            file: "fsl-route/src/lib.rs".to_owned(),
            item: "same_kind".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/causes.rs".to_owned(),
            item: "ProtocolClauseSnapshot::catalog_code".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/mod.rs".to_owned(),
            item: "evaluate_declaration".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/s6a/mod.rs".to_owned(),
            item: "S6aFamilyKind::family".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/family.rs".to_owned(),
            item: "ValueFunctionFamily::evaluate".to_owned(),
        },
        // FR-107, FR-090 lines 44-45: `ProtocolClause`'s own
        // per-family S6a evaluator, the same seam shape as
        // `ValueFunctionFamily::evaluate` immediately above -- the S6a
        // family kind's "one variant per family that implements
        // `ReferenceEvaluation`" rule growing by one family, not a new
        // kind of seam.
        SeamLocation {
            file: "fsl-eval/src/value/expression/s6a/protocol_clause.rs".to_owned(),
            item: "ProtocolClauseFamily::evaluate".to_owned(),
        },
        SeamLocation {
            file: "fsl-semantics-check/src/check/check/typing.rs".to_owned(),
            item: "Typer::infer_form".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/evaluate.rs".to_owned(),
            item: "Machine::apply_as".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/evaluate.rs".to_owned(),
            item: "Machine::apply_projection_and_reach".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/evaluate.rs".to_owned(),
            item: "Machine::apply_arithmetic".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/evaluate.rs".to_owned(),
            item: "Machine::apply_comparison_and_read".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/evaluate.rs".to_owned(),
            item: "Machine::apply_construction_and_call".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/evaluate.rs".to_owned(),
            item: "Machine::apply_population_and_dispatch".to_owned(),
        },
        SeamLocation {
            file: "fsl-semantics-check/src/check/lowering.rs".to_owned(),
            item: "Lowering::lower_node".to_owned(),
        },
        SeamLocation {
            file: "fsl-semantics-check/src/check/capability.rs".to_owned(),
            item: "capability_applies_to_declaration".to_owned(),
        },
        SeamLocation {
            file: "fsl-forms/src/dispatch.rs".to_owned(),
            item: "dispatch".to_owned(),
        },
        SeamLocation {
            file: "fsl-replay-engine/src/execute.rs".to_owned(),
            item: "replay_selected_function".to_owned(),
        },
        // FR-100: `fsl_replay::spine::run`'s own seam over
        // `FamilyOutcome`, mirroring `execute::replay`'s above.
        SeamLocation {
            file: "fsl-replay-spine/src/spine/call.rs".to_owned(),
            item: "convert_outcome_resolving".to_owned(),
        },
        // FR-043-AC-17: the decisive-atom reader's `match` over
        // `FamilyOutcome` (`decisive_over`), mirroring `convert_outcome_resolving`'s
        // above.
        SeamLocation {
            file: "fsl-replay-clause/src/spine/clause/temporal.rs".to_owned(),
            item: "decisive_over".to_owned(),
        },
        // The package route's decisive-atom reader, mirroring the compiled
        // route's `decisive_over` above.
        SeamLocation {
            file: "fsl-replay-clause/src/spine/clause/temporal/package_selection.rs".to_owned(),
            item: "decisive_over".to_owned(),
        },
        // FR-337: the temporal letter reader's `match` over `FamilyOutcome`
        // (`ObservedLetters::reading`, shared by `atom` and `activation`), mirroring `execute::replay`'s above.
        SeamLocation {
            file: "fsl-eval/src/temporal/observed.rs".to_owned(),
            item: "ObservedLetters::reading".to_owned(),
        },
        // The window-expression reader's `match` over `FamilyOutcome`
        // (`ObservedWindowSource::read`), mirroring `ObservedLetters::reading`.
        SeamLocation {
            file: "fsl-eval/src/temporal/observed_window.rs".to_owned(),
            item: "ObservedWindowSource::read".to_owned(),
        },
        // The aggregate-expression reader's `match` over `FamilyOutcome`
        // (`reading`, which `read` calls),
        // mirroring `ObservedLetters::reading`.
        SeamLocation {
            file: "fsl-eval/src/temporal/observed_aggregate.rs".to_owned(),
            item: "reading".to_owned(),
        },
        // The protocol simulation's loop-proof and value-route readers.
        SeamLocation {
            file: "fsl-eval/src/simulation/protocol.rs".to_owned(),
            item: "loop_value_outcome".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/simulation/protocol.rs".to_owned(),
            item: "value_outcome".to_owned(),
        },
        SeamLocation {
            file: "fsl-eval/src/value/expression/diagnostic.rs".to_owned(),
            item: "evaluation".to_owned(),
        },
        // FR-357: `replay_value_parity`'s own seam over `FamilyOutcome`,
        // mirroring `execute::replay`'s above.
        SeamLocation {
            file: "fsl-replay-engine/src/execute/value_parity.rs".to_owned(),
            item: "settle".to_owned(),
        },
        // FSpec FR-483: the value-validity check arm's own seam over
        // `FamilyOutcome`, mirroring `replay_value_parity`'s above.
        SeamLocation {
            file: "fsl-replay-engine/src/value_check.rs".to_owned(),
            item: "ValueTarget::evaluate_with_case_budget".to_owned(),
        },
    ]
    .into_iter()
    .collect()
}

/// A `syn` walk over one parsed file, finding the innermost `fn` (a bare
/// module-level function, or an `impl` method qualified as `Type::method`)
/// whose span contains `target_line`. Picks the smallest enclosing span so
/// a nested item (there are none at seam sites today, but a future match
/// inside a closure or a nested `fn` should still resolve to its own
/// immediate item, not an outer one) wins over a larger ancestor.
struct EnclosingItem {
    target_line: u32,
    current_impl_self: Option<String>,
    found: Option<(String, u32)>,
}

impl EnclosingItem {
    fn consider(&mut self, span: proc_macro2::Span, name: String) {
        let start = span.start().line as u32;
        let end = span.end().line as u32;
        if start <= self.target_line && self.target_line <= end {
            let width = end - start;
            if self.found.as_ref().is_none_or(|(_, best)| width < *best) {
                self.found = Some((name, width));
            }
        }
    }
}

impl<'ast> Visit<'ast> for EnclosingItem {
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let previous = self
            .current_impl_self
            .replace(fsl_string_edge::impl_self_name(&node.self_ty));
        syn::visit::visit_item_impl(self, node);
        self.current_impl_self = previous;
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        self.consider(node.span(), node.sig.ident.to_string());
        syn::visit::visit_item_fn(self, node);
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let name = match &self.current_impl_self {
            Some(self_ty) => format!("{self_ty}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        self.consider(node.span(), name);
        syn::visit::visit_impl_item_fn(self, node);
    }
}

/// Resolve a 1-based `line` in `source` to its innermost enclosing
/// function's name (see [`EnclosingItem`]). `None` if `source` fails to
/// parse or no function's span contains `line`.
fn enclosing_item_name(source: &str, line: u32) -> Option<String> {
    let parsed = syn::parse_file(source).ok()?;
    let mut visitor = EnclosingItem {
        target_line: line,
        current_impl_self: None,
        found: None,
    };
    visitor.visit_file(&parsed);
    visitor.found.map(|(name, _)| name)
}

/// Build `package`'s `--lib` target with `rustflags` appended to
/// `RUSTFLAGS` (empty for a normal build) and collect every `E0004`
/// diagnostic's primary span, resolved to its enclosing item ([`SeamLocation`]),
/// plus whether the build itself succeeded and its raw stderr (F15: needed
/// to tell a genuine compile failure apart from `--offline` dependency
/// resolution failing before rustc ever runs).
///
/// **Its own `--target-dir` (PR #262 review, finding F7).** This function
/// runs `cargo build` eleven times with different `RUSTFLAGS` (three plain
/// builds, then seven probe builds); without a target dir of its own, it inherited whatever
/// `CARGO_TARGET_DIR` the caller had set -- the same directory `cargo
/// test`/`cargo clippy` use elsewhere in the same `make ci` run. Each
/// RUSTFLAGS flip invalidates that whole dependency graph's incremental
/// cache, and the next unrelated build in the same directory pays to
/// rebuild it again. A `seam-probe` subdirectory of the caller's own
/// `CARGO_TARGET_DIR` when one is set, or `target/seam-probe` (the same
/// relative-to-workspace-root idiom `ci-clean-build`'s own `--target-dir
/// target/clean` already uses in the Makefile) otherwise, keeps this
/// probe's own RUSTFLAGS churn out of the shared target dir without also
/// planting a second, redundant build tree in every worktree that already
/// sets its own `CARGO_TARGET_DIR` (PR #434 review, LOW-5).
#[implements("FR-063-AC-1", "FR-063-AC-3")]
fn build_and_collect_e0004(
    workspace_root: &Path,
    package: &str,
    rustflags: &str,
    evaluator: Option<&evaluator::Overlay>,
) -> Result<(bool, BTreeSet<SeamLocation>, String)> {
    let target_dir = match std::env::var_os("CARGO_TARGET_DIR") {
        Some(dir) if !dir.is_empty() => Path::new(&dir).join("seam-probe"),
        _ => PathBuf::from("target/seam-probe"),
    };
    let mut command = Command::new("cargo");
    command.current_dir(workspace_root);
    command.args(["build", "--locked", "--offline", "-p", package]);
    command.args(["--lib", "--message-format=json", "--target-dir"]);
    command.arg(&target_dir);
    if let Some(leaf) = evaluator {
        let path = serde_json::Value::String(leaf.path().display().to_string());
        command.arg("--config").arg(format!("paths=[{path}]"));
    }
    if !rustflags.is_empty() {
        command.env("RUSTFLAGS", rustflags);
    }
    let output = command
        .output()
        .map_err(|source| Error::SeamProbeSpawn { source })?;
    let succeeded = output.status.success();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let locations = collect_e0004(workspace_root, package, &stdout, !rustflags.is_empty())?;
    Ok((succeeded, locations, stderr))
}

/// Read Cargo's native compiler messages. Unrelated errors invalidate a
/// probe even when every expected exhaustiveness location is also present.
#[implements("FR-063-AC-1")]
fn collect_e0004(
    workspace_root: &Path,
    package: &str,
    stdout: &str,
    probe: bool,
) -> Result<BTreeSet<SeamLocation>> {
    let mut unrelated_errors = Vec::new();
    let mut raw_lines: BTreeSet<(String, u32)> = BTreeSet::new();
    for line in stdout.lines() {
        let Ok(value) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if value.get("reason").and_then(serde_json::Value::as_str) != Some("compiler-message") {
            continue;
        }
        let Some(message) = value.get("message") else {
            continue;
        };
        let is_e0004 = message
            .get("code")
            .and_then(|code| code.get("code"))
            .and_then(serde_json::Value::as_str)
            == Some("E0004");
        if !is_e0004 {
            if probe && message.get("level").and_then(serde_json::Value::as_str) == Some("error") {
                unrelated_errors.push(line.to_owned());
            }
            continue;
        }
        let Some(spans) = message.get("spans").and_then(serde_json::Value::as_array) else {
            continue;
        };
        for span in spans {
            if span.get("is_primary").and_then(serde_json::Value::as_bool) != Some(true) {
                continue;
            }
            let file = span.get("file_name").and_then(serde_json::Value::as_str);
            let line_start = span.get("line_start").and_then(serde_json::Value::as_u64);
            if let (Some(file), Some(line_start)) = (file, line_start) {
                raw_lines.insert((file.to_owned(), line_start as u32));
            }
        }
    }
    if !unrelated_errors.is_empty() {
        return Err(Error::SeamProbeUnexpectedErrors {
            package: package.to_owned(),
            diagnostics: unrelated_errors.join("\n"),
        });
    }
    let mut locations = BTreeSet::new();
    for (file, line) in raw_lines {
        let path = workspace_root.join(&file);
        let source = fs::read_to_string(&path)
            .map_err(|source| Error::SeamProbeReadSource { path, source })?;
        let item = enclosing_item_name(&source, line)
            .unwrap_or_else(|| format!("<unresolved item at line {line}>"));
        locations.insert(SeamLocation { file, item });
    }
    Ok(locations)
}

/// F15: `--offline` on a registry cargo has not yet fetched into makes
/// dependency *resolution* fail before rustc ever runs -- no compiler
/// message, no `E0004`, just a non-zero exit and a cargo-authored error on
/// stderr. That is not "the normal build failed to compile"; reporting it
/// as one hides the real, actionable cause (a cold `--offline` registry,
/// fixable by a warm build first) behind a message that reads like a
/// genuine seam regression. Cargo's own offline-resolution error always
/// names the flag it could not honor; this checks for that literal
/// substring rather than guessing at cargo's exact wording, which changes
/// across versions.
///
/// `#[string_edge]` (PR #262 review, nit): this is exactly the class of
/// unmarked literal-substring branch gate `xtask string-edge` exists to
/// find -- including, previously, inside this tool itself.
#[string_edge]
fn offline_registry_unavailable(stderr: &str) -> bool {
    stderr.contains("--offline")
}

/// One probe build: a workspace package whose seams it reports, and the
/// `RUSTFLAGS` it is built under.
///
/// Each build enables the probe arms of its dependencies so their seams
/// cannot prevent rustc reaching the selected owner. The forms dispatch has
/// its own `seam_probe_forms` cfg. Semantic checking uses `seam_probe`;
/// route and eval add `seam_probe_downstream`; the spine also enables the
/// route/eval arms; the replay engine adds the spine arms; and the clause
/// owner enables the engine arms with `seam_probe_replay_downstream`.
/// Each build must fail and their union must equal the checked-in list.
const PROBE_BUILDS: [(&str, &str); 7] = [
    ("fsl-forms", "--cfg seam_probe_forms"),
    ("fsl-semantics-check", "--cfg seam_probe"),
    ("fsl-route", "--cfg seam_probe --cfg seam_probe_downstream"),
    ("fsl-eval", "--cfg seam_probe --cfg seam_probe_downstream"),
    (
        "fsl-replay-spine",
        "--cfg seam_probe --cfg seam_probe_downstream --cfg seam_probe_route_downstream \
         --cfg seam_probe_eval_downstream",
    ),
    (
        "fsl-replay-engine",
        "--cfg seam_probe --cfg seam_probe_downstream --cfg seam_probe_route_downstream \
         --cfg seam_probe_eval_downstream --cfg seam_probe_spine_downstream",
    ),
    (
        "fsl-replay-clause",
        "--cfg seam_probe --cfg seam_probe_downstream --cfg seam_probe_route_downstream \
         --cfg seam_probe_eval_downstream --cfg seam_probe_replay_downstream --cfg seam_probe_spine_downstream",
    ),
];

/// The normal builds, with no probe cfg: the root crate, which builds every
/// crate it depends on, and `fsl-route` and `fsl-eval`, which it does not
/// (see [`PROBE_BUILDS`]).
const NORMAL_BUILDS: [&str; 3] = ["filament-spec-language", "fsl-route", "fsl-eval"];

/// One probe build's result: whether it compiled, and the `E0004`
/// locations it reported.
struct ProbeBuild {
    package: &'static str,
    succeeded: bool,
    locations: BTreeSet<SeamLocation>,
}

/// Compare every probe build's result against the checked-in list.
///
/// A probe build that compiled is an error, but not an early one: the
/// comparison runs over every build first, so the error names the package
/// that compiled and the checked-in locations no build reported
/// (FR-063-AC-2, TC-161 step 4). `fsl-route` holds
/// one seam, so adding a probe arm to that seam makes the whole build
/// compile, and the missing location is the only thing that says which seam
/// it was.
fn compare_probe_builds(builds: &[ProbeBuild], checked_in: &BTreeSet<SeamLocation>) -> Result<()> {
    let reported: BTreeSet<SeamLocation> = builds
        .iter()
        .flat_map(|build| build.locations.iter().cloned())
        .collect();
    let unexpected_but_present: Vec<_> = reported.difference(checked_in).cloned().collect();
    let expected_but_missing: Vec<_> = checked_in.difference(&reported).cloned().collect();
    let compiled: Vec<&str> = builds
        .iter()
        .filter(|build| build.succeeded)
        .map(|build| build.package)
        .collect();
    if !compiled.is_empty() {
        return Err(Error::SeamProbeBuildUnexpectedlySucceeded {
            packages: compiled.join(", "),
            expected_but_missing: format!("{expected_but_missing:?}"),
        });
    }
    if !unexpected_but_present.is_empty() || !expected_but_missing.is_empty() {
        return Err(Error::SeamProbeMismatch {
            unexpected_but_present: format!("{unexpected_but_present:?}"),
            expected_but_missing: format!("{expected_but_missing:?}"),
        });
    }
    Ok(())
}

/// `cargo xtask seam-probe`: FR-063's two required assertions (probe builds
/// that fail with exactly the checked-in `E0004` locations, and a normal
/// build that succeeds with none), then the checked-in-list comparison
/// itself.
#[implements("FR-063-AC-1", "FR-063-AC-2", "FR-063-AC-3")]
pub fn run(workspace_root: &Path) -> Result<String> {
    let model_arms = state_model_arm_report(workspace_root)?;
    // FR-063 constraint: assert the probe build fails AND the normal build
    // succeeds -- one without the other is half a test. If `--cfg
    // seam_probe` silently stopped being applied, only checking the normal
    // build would never notice.
    for package in NORMAL_BUILDS {
        let (normal_succeeded, normal_locations, normal_stderr) =
            build_and_collect_e0004(workspace_root, package, "", None)?;
        if !normal_succeeded {
            if offline_registry_unavailable(&normal_stderr) {
                return Err(Error::SeamProbeOfflineRegistryUnavailable {
                    stderr: normal_stderr,
                });
            }
            return Err(Error::SeamProbeNormalBuildFailed {
                stderr: normal_stderr,
            });
        }
        if !normal_locations.is_empty() {
            return Err(Error::SeamProbeNormalBuildHasE0004 {
                locations: format!("{normal_locations:?}"),
            });
        }
    }
    let mut probe_results = Vec::new();
    let mut evaluator = None;
    for (package, rustflags) in PROBE_BUILDS {
        if package == "fsl-eval" {
            let (succeeded, locations, stderr) =
                build_and_collect_e0004(workspace_root, package, rustflags, None)?;
            if locations.is_empty() && offline_registry_unavailable(&stderr) {
                return Err(Error::SeamProbeOfflineRegistryUnavailable { stderr });
            }
            evaluator = Some(evaluator::Overlay::prepare(
                workspace_root,
                ProbeBuild {
                    package: "filament-eval",
                    succeeded,
                    locations,
                },
            )?);
        }
        let (probe_succeeded, locations, probe_stderr) =
            build_and_collect_e0004(workspace_root, package, rustflags, evaluator.as_ref())?;
        if !probe_succeeded && locations.is_empty() && offline_registry_unavailable(&probe_stderr) {
            return Err(Error::SeamProbeOfflineRegistryUnavailable {
                stderr: probe_stderr,
            });
        }
        probe_results.push(ProbeBuild {
            package,
            succeeded: probe_succeeded,
            locations,
        });
    }
    let checked_in = checked_in_locations();
    compare_probe_builds(&probe_results, &checked_in)?;
    // Generated from `checked_in_locations()` itself (PR #434 review,
    // optional item), not hand-written prose: a location added or removed
    // there is reflected here automatically, instead of needing this
    // summary edited to match in the same change.
    let locations = checked_in
        .iter()
        .map(|location| format!("{}::{}", location.file, location.item))
        .collect::<Vec<_>>()
        .join(", ");
    Ok(format!(
        "seam-probe: 17 pinned evaluator locations and {} checked-in locations confirmed under RUSTFLAGS=--cfg seam_probe (fsl-forms: seam_probe_forms) \
         (fsl-forms, fsl-semantics-check, then fsl-route, fsl-eval, fsl-replay-spine, fsl-replay-engine and fsl-replay-clause); normal builds have none: \
         {locations}.\n{model_arms}",
        checked_in.len()
    ))
}

/// FR-300: qualify the production StateModel S1/S3 arms and inspect S2's
/// actual forms dispatch table alongside rustc's function-level evidence.
/// E0004 alone cannot distinguish two missing variants in one function.
pub fn state_model_arm_report(workspace_root: &Path) -> Result<String> {
    let sites = [
        (
            "S1 prefix",
            "fsl-semantics-check/src/family/mod.rs",
            "FamilyKind",
            "catalog_code_prefix",
            "Self",
            vec!["StateModel"],
        ),
        (
            "S3 hook",
            "fsl-semantics-check/src/check/state_model.rs",
            "StateModelFamily",
            "check",
            "Form",
            vec!["Attribute", "AllInstances", "Lookup", "Reaches", "Dispatch"],
        ),
    ];
    let mut report = Vec::new();
    let mut missing = Vec::new();
    for (stage, file, owner, method, prefix, variants) in sites {
        let path = workspace_root.join(file);
        let source = fs::read_to_string(&path).map_err(|source| Error::SeamProbeReadSource {
            path: path.clone(),
            source,
        })?;
        let parsed = syn::parse_file(&source).map_err(|error| Error::SeamProbeMismatch {
            unexpected_but_present: format!("{}: {error}", path.display()),
            expected_but_missing: "valid production Rust syntax".to_owned(),
        })?;
        let mut arms = ModelArms {
            prefix,
            variants: BTreeSet::new(),
            wildcard: false,
        };
        for item in parsed.items {
            if let syn::Item::Impl(item) = item {
                if fsl_string_edge::impl_self_name(&item.self_ty) != owner {
                    continue;
                }
                for item in item.items {
                    if let syn::ImplItem::Fn(item) = item {
                        if item.sig.ident == method {
                            arms.visit_block(&item.block);
                        }
                    }
                }
            }
        }
        for variant in variants {
            let location =
                format!("StateModel {stage} arm {file}::{owner}::{method}::{prefix}::{variant}");
            if arms.variants.contains(variant) && !arms.wildcard {
                report.push(location);
            } else {
                missing.push(location);
            }
        }
    }
    if !missing.is_empty() {
        return Err(Error::SeamProbeMismatch {
            unexpected_but_present: "[]".to_owned(),
            expected_but_missing: format!("{missing:?}"),
        });
    }
    report.push(forms_s2_report(workspace_root)?);
    Ok(format!("{}\n", report.join("\n")))
}

/// Inspect the S2 dispatch table itself. An S3 typing arm cannot establish
/// that a family has an S2 producer. Keep a known Value entry as a control so
/// a missing or renamed production table cannot silently report absence.
#[string_edge]
fn forms_s2_report(workspace_root: &Path) -> Result<String> {
    const FILE: &str = "fsl-forms/src/dispatch.rs";
    let path = workspace_root.join(FILE);
    let source = fs::read_to_string(&path).map_err(|source| Error::SeamProbeReadSource {
        path: path.clone(),
        source,
    })?;
    let parsed = syn::parse_file(&source).map_err(|error| Error::SeamProbeMismatch {
        unexpected_but_present: format!("{}: {error}", path.display()),
        expected_but_missing: "valid production Rust syntax".to_owned(),
    })?;
    let dispatch = parsed.items.iter().find_map(|item| match item {
        syn::Item::Fn(function) if function.sig.ident == "dispatch" => Some(function),
        _ => None,
    });
    let arms = dispatch
        .and_then(|function| {
            function
                .block
                .stmts
                .iter()
                .find_map(|statement| match statement {
                    syn::Stmt::Expr(syn::Expr::Match(expression), _) => Some(&expression.arms),
                    _ => None,
                })
        })
        .ok_or_else(|| Error::SeamProbeMismatch {
            unexpected_but_present: "[]".to_owned(),
            expected_but_missing: format!("{FILE}::dispatch match kind"),
        })?;
    fn production(arm: &syn::Arm) -> Option<&syn::Path> {
        let syn::Expr::Call(call) = &*arm.body else {
            return None;
        };
        let syn::Expr::Path(function) = &*call.func else {
            return None;
        };
        Some(&function.path)
    }
    let is_call = |path: &syn::Path, module: &str, function: &str| {
        path.segments.len() == 2
            && path.segments[0].ident == module
            && path.segments[1].ident == function
    };
    let value_present = arms.iter().any(|arm| {
        matches!(&arm.pat, syn::Pat::Path(pattern) if pattern.path.segments.last().is_some_and(|segment| segment.ident == "Function"))
            && production(arm).is_some_and(|path| is_call(path, "value", "function"))
    });
    if !value_present || arms.iter().any(|arm| matches!(arm.pat, syn::Pat::Wild(_))) {
        return Err(Error::SeamProbeMismatch {
            unexpected_but_present: "[]".to_owned(),
            expected_but_missing: format!(
                "{FILE}::dispatch Value producer (LeadingTokenKind::Function => value::function) without wildcard"
            ),
        });
    }
    let state_model_arms: Vec<&syn::Arm> = arms
        .iter()
        .filter(|arm| {
            production(arm).is_some_and(|path| {
                path.segments
                    .iter()
                    .any(|segment| segment.ident == "state_model")
            })
        })
        .collect();
    // ADR-016 FP-1/FP-3 as amended by FR-380: the one `StateModel`
    // declaration with a leading token is `bound`, so the declaration
    // dispatch has exactly the arm `Bound => state_model::population_bound`.
    // Any other `state_model::` arm contradicts the design.
    let is_bound_arm = |arm: &syn::Arm| {
        matches!(&arm.pat, syn::Pat::Path(pattern) if pattern.path.segments.last().is_some_and(|segment| segment.ident == "Bound"))
            && production(arm).is_some_and(|path| is_call(path, "state_model", "population_bound"))
    };
    if let Some(other) = state_model_arms.iter().find(|arm| !is_bound_arm(arm)) {
        let called = production(other)
            .and_then(|path| path.segments.last())
            .map_or_else(String::new, |segment| segment.ident.to_string());
        return Err(Error::SeamProbeMismatch {
            unexpected_but_present: format!("{FILE}::dispatch state_model::{called} arm"),
            expected_but_missing:
                "only the `Bound => state_model::population_bound` StateModel arm in the declaration dispatch (ADR-016 FP-1, FP-3)".to_owned(),
        });
    }
    if state_model_arms.len() != 1 {
        return Err(Error::SeamProbeMismatch {
            unexpected_but_present: "[]".to_owned(),
            expected_but_missing: format!(
                "{FILE}::dispatch StateModel arm (LeadingTokenKind::Bound => state_model::population_bound)"
            ),
        });
    }
    Ok(format!(
        "StateModel S2 arm Bound => state_model::population_bound (ADR-016 FP-1, FP-3, FR-380): {FILE}::dispatch (Value producer present)"
    ))
}

struct ModelArms<'a> {
    prefix: &'a str,
    variants: BTreeSet<String>,
    wildcard: bool,
}

#[cfg(test)]
mod state_model_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("TC-791", "FR-300-AC-3")]
    #[test]
    fn state_model_arm_report_reads_the_production_matches() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let report = state_model_arm_report(root).unwrap();
        for stage in ["S1 prefix", "S3 hook"] {
            assert!(
                report.contains(&format!("StateModel {stage} arm")),
                "{report}"
            );
        }
        assert!(
            report.contains(
                "StateModel S2 arm Bound => state_model::population_bound (ADR-016 FP-1, FP-3, FR-380): fsl-forms/src/dispatch.rs::dispatch"
            ),
            "{report}"
        );
        assert!(!report.contains("StateModel S2 hook arm"), "{report}");
    }

    #[derive(Default)]
    struct LookupArm {
        span: Option<proc_macro2::Span>,
    }

    impl<'ast> Visit<'ast> for LookupArm {
        fn visit_arm(&mut self, arm: &'ast syn::Arm) {
            if let syn::Pat::Struct(pattern) = &arm.pat {
                let segments: Vec<_> = pattern
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect();
                if segments == ["Form", "Lookup"] {
                    self.span = Some(arm.span());
                }
            }
            syn::visit::visit_arm(self, arm);
        }
    }

    fn offset(source: &str, position: proc_macro2::LineColumn) -> usize {
        source
            .split_inclusive('\n')
            .take(position.line - 1)
            .map(str::len)
            .sum::<usize>()
            + position.column
    }

    #[trace("TC-791", "FR-300-AC-3")]
    #[test]
    fn deleting_the_actual_s1_state_model_arm_names_it_as_missing() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        for file in [
            "fsl-semantics-check/src/family/mod.rs",
            "fsl-forms/src/dispatch.rs",
            "fsl-semantics-check/src/check/state_model.rs",
        ] {
            let destination = scratch.path().join(file);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(root.join(file), destination).unwrap();
        }
        state_model_arm_report(scratch.path()).unwrap();
        let file = scratch.path().join("fsl-semantics-check/src/family/mod.rs");
        let source = fs::read_to_string(&file).unwrap();
        let arm = "            Self::StateModel => STATE_MODEL_CATALOG_PREFIX,\n";
        let changed = source.replace(arm, "");
        assert_ne!(changed, source, "the actual S1 StateModel arm was found");
        fs::write(file, changed).unwrap();

        let message = state_model_arm_report(scratch.path())
            .expect_err("removing the S1 prefix arm must fail the report")
            .to_string();
        assert!(message.contains("expected-but-missing"), "{message}");
        assert!(message.contains("StateModel S1 prefix arm"), "{message}");
    }

    #[trace("TC-791", "FR-300-AC-3")]
    #[test]
    fn deleting_the_actual_s3_lookup_arm_names_it_as_missing() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        for file in [
            "fsl-semantics-check/src/family/mod.rs",
            "fsl-forms/src/dispatch.rs",
            "fsl-semantics-check/src/check/state_model.rs",
        ] {
            let destination = scratch.path().join(file);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(root.join(file), destination).unwrap();
        }
        // Establish green on the scratch source before deleting an actual
        // production arm; the probe's expected list is never rewritten.
        state_model_arm_report(scratch.path()).unwrap();
        let file = scratch
            .path()
            .join("fsl-semantics-check/src/check/state_model.rs");
        let mut source = fs::read_to_string(&file).unwrap();
        let mut arm = LookupArm::default();
        arm.visit_file(&syn::parse_file(&source).unwrap());
        let span = arm.span.expect("the real S3 Form::Lookup arm");
        source.replace_range(
            offset(&source, span.start())..offset(&source, span.end()),
            "",
        );
        fs::write(file, source).unwrap();
        let error = run(scratch.path()).expect_err("the actual seam-probe must reject deletion");
        let message = error.to_string();
        assert!(message.contains("expected-but-missing"), "{message}");
        assert!(
            message.contains("StateModel S3 hook arm")
                && message.contains("StateModelFamily::check::Form::Lookup"),
            "{message}"
        );
        eprintln!("{message}");
    }

    #[trace("TC-791", "FR-300-AC-3")]
    #[test]
    fn a_qualified_state_model_arm_in_the_s2_dispatch_is_rejected() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        for file in [
            "fsl-semantics-check/src/family/mod.rs",
            "fsl-forms/src/dispatch.rs",
            "fsl-semantics-check/src/check/state_model.rs",
        ] {
            let destination = scratch.path().join(file);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(root.join(file), destination).unwrap();
        }
        state_model_arm_report(scratch.path()).unwrap();
        let file = scratch.path().join("fsl-forms/src/dispatch.rs");
        let source = fs::read_to_string(&file).unwrap();
        let changed = source.replace(
            "LeadingTokenKind::Body => protocol_clause::operation_body(construct),",
            "LeadingTokenKind::Body => crate::state_model::declaration(construct),",
        );
        assert_ne!(changed, source, "the real Body arm was found");
        fs::write(file, changed).unwrap();
        let error = state_model_arm_report(scratch.path())
            .expect_err("a StateModel arm in the declaration dispatch contradicts the design");
        let message = error.to_string();
        assert!(message.contains("state_model::"), "{message}");
    }

    #[trace("TC-791", "FR-300-AC-3")]
    #[test]
    fn a_second_state_model_arm_or_a_missing_bound_arm_in_the_s2_dispatch_is_rejected() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        for file in [
            "fsl-semantics-check/src/family/mod.rs",
            "fsl-forms/src/dispatch.rs",
            "fsl-semantics-check/src/check/state_model.rs",
        ] {
            let destination = scratch.path().join(file);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(root.join(file), destination).unwrap();
        }
        state_model_arm_report(scratch.path()).unwrap();
        let file = scratch.path().join("fsl-forms/src/dispatch.rs");
        let source = fs::read_to_string(&file).unwrap();
        let bound = "LeadingTokenKind::Bound => state_model::population_bound(construct),";
        assert!(source.contains(bound), "the real Bound arm was found");
        // A renamed Bound arm is not the expected arm.
        fs::write(
            &file,
            source.replace(
                bound,
                "LeadingTokenKind::Bound => state_model::other(construct),",
            ),
        )
        .unwrap();
        let message = state_model_arm_report(scratch.path())
            .unwrap_err()
            .to_string();
        assert!(message.contains("state_model::other"), "{message}");
        // The Bound arm deleted: the expected arm is missing.
        fs::write(
            &file,
            source.replace(bound, "LeadingTokenKind::Bound => value::alias(construct),"),
        )
        .unwrap();
        let message = state_model_arm_report(scratch.path())
            .unwrap_err()
            .to_string();
        assert!(
            message.contains("expected-but-missing") && message.contains("population_bound"),
            "{message}"
        );
    }

    #[trace("TC-791")]
    #[test]
    fn renaming_the_actual_s2_value_producer_is_rejected() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        for file in [
            "fsl-semantics-check/src/family/mod.rs",
            "fsl-forms/src/dispatch.rs",
            "fsl-semantics-check/src/check/state_model.rs",
        ] {
            let destination = scratch.path().join(file);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(root.join(file), destination).unwrap();
        }
        state_model_arm_report(scratch.path()).unwrap();
        let file = scratch.path().join("fsl-forms/src/dispatch.rs");
        let source = fs::read_to_string(&file).unwrap();
        let changed = source.replace(
            "LeadingTokenKind::Function => value::function(construct)",
            "LeadingTokenKind::Function => value::alias(construct)",
        );
        assert_ne!(changed, source, "the real S2 Value producer was found");
        fs::write(file, changed).unwrap();
        let error = state_model_arm_report(scratch.path())
            .expect_err("the actual S2 Value producer must be verified");
        let message = error.to_string();
        assert!(message.contains("expected-but-missing"), "{message}");
        assert!(
            message.contains("fsl-forms/src/dispatch.rs::dispatch")
                && message.contains("Value producer"),
            "{message}"
        );
    }
}

impl ModelArms<'_> {
    /// Record the variant of `prefix` each case of `pattern` names, at any
    /// nesting of `|`.
    #[implements("FR-356-AC-10")]
    fn pattern(&mut self, pattern: &syn::Pat) {
        struct Cases<'m, 'p>(&'m mut ModelArms<'p>);
        impl<'a> filament_walk::Walk for Cases<'a, '_> {
            type Node = &'a syn::Pat;
            type Frame = ();
            type Stop = std::convert::Infallible;

            fn enter(
                &mut self,
                pattern: &'a syn::Pat,
                children: &mut filament_walk::Children<'_, &'a syn::Pat>,
            ) -> std::ops::ControlFlow<Self::Stop> {
                let path = match pattern {
                    syn::Pat::Path(pattern) => Some(&pattern.path),
                    syn::Pat::Struct(pattern) => Some(&pattern.path),
                    syn::Pat::TupleStruct(pattern) => Some(&pattern.path),
                    syn::Pat::Or(pattern) => {
                        children.extend(&pattern.cases);
                        None
                    }
                    _ => None,
                };
                if let Some(path) = path {
                    if path.segments.len() == 2 && path.segments[0].ident == self.0.prefix {
                        self.0.variants.insert(path.segments[1].ident.to_string());
                    }
                }
                std::ops::ControlFlow::Continue(())
            }

            fn exit(&mut self, (): ()) -> std::ops::ControlFlow<Self::Stop> {
                std::ops::ControlFlow::Continue(())
            }
        }
        let std::ops::ControlFlow::Continue(()) = filament_walk::walk(&mut Cases(self), pattern);
    }
}

impl<'ast> Visit<'ast> for ModelArms<'_> {
    fn visit_expr_match(&mut self, expression: &'ast syn::ExprMatch) {
        let mut matched = ModelArms {
            prefix: self.prefix,
            variants: BTreeSet::new(),
            wildcard: false,
        };
        for arm in &expression.arms {
            matched.pattern(&arm.pat);
        }
        if !matched.variants.is_empty() {
            self.wildcard |= expression
                .arms
                .iter()
                .any(|arm| matches!(arm.pat, syn::Pat::Wild(_) | syn::Pat::Ident(_)));
            self.variants.extend(matched.variants);
        }
        syn::visit::visit_expr_match(self, expression);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// Records the qualified name of every function that holds a `match`
    /// expression in one parsed file (the naming [`EnclosingItem`] uses).
    #[derive(Default)]
    struct FunctionsWithMatch {
        current_impl_self: Option<String>,
        current_fn: Vec<String>,
        found: BTreeSet<String>,
    }

    impl<'ast> Visit<'ast> for FunctionsWithMatch {
        fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
            let previous = self
                .current_impl_self
                .replace(fsl_string_edge::impl_self_name(&node.self_ty));
            syn::visit::visit_item_impl(self, node);
            self.current_impl_self = previous;
        }

        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            self.current_fn.push(node.sig.ident.to_string());
            syn::visit::visit_item_fn(self, node);
            self.current_fn.pop();
        }

        fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
            let name = match &self.current_impl_self {
                Some(self_ty) => format!("{self_ty}::{}", node.sig.ident),
                None => node.sig.ident.to_string(),
            };
            self.current_fn.push(name);
            syn::visit::visit_impl_item_fn(self, node);
            self.current_fn.pop();
        }

        fn visit_expr_match(&mut self, node: &'ast syn::ExprMatch) {
            if let Some(name) = self.current_fn.last() {
                self.found.insert(name.clone());
            }
            syn::visit::visit_expr_match(self, node);
        }
    }

    /// Every checked-in location names a function that exists in its file
    /// and holds a `match`, so a renamed, moved or deleted seam fails here
    /// as well as in the probe build.
    #[trace("TC-161", "FR-063-AC-6")]
    #[test]
    fn checked_in_locations_name_functions_that_hold_a_match() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives one level below the workspace root");
        for location in checked_in_locations() {
            let source = fs::read_to_string(workspace_root.join(&location.file))
                .unwrap_or_else(|error| panic!("{}: {error}", location.file));
            let parsed = syn::parse_file(&source)
                .unwrap_or_else(|error| panic!("{}: {error}", location.file));
            let mut visitor = FunctionsWithMatch::default();
            visitor.visit_file(&parsed);
            assert!(
                visitor.found.contains(&location.item),
                "{location:?} names no function holding a match; functions with one: {:?}",
                visitor.found
            );
        }
    }

    /// FR-390-AC-13 / TC-1074: protocol slots use the existing
    /// `evaluate_declaration` dispatch arm and the one S6a
    /// `ProtocolClauseFamily::evaluate` seam. The full `seam-probe` build
    /// confirms those exact matches are the compile-fail evidence; this
    /// focused check keeps both locations in the checked-in probe contract.
    #[ix_trace_rs::trace("TC-1074", "FR-390-AC-13")]
    #[test]
    fn protocol_slots_keep_the_single_protocol_clause_seam() {
        let locations = checked_in_locations();
        assert!(locations.contains(&SeamLocation {
            file: "fsl-eval/src/value/expression/mod.rs".to_owned(),
            item: "evaluate_declaration".to_owned(),
        }));
        assert!(locations.contains(&SeamLocation {
            file: "fsl-eval/src/value/expression/s6a/protocol_clause.rs".to_owned(),
            item: "ProtocolClauseFamily::evaluate".to_owned(),
        }));
        assert_eq!(
            locations
                .iter()
                .filter(|location| location.item == "ProtocolClauseFamily::evaluate")
                .count(),
            1,
            "protocol slots must share the one ProtocolClause evaluation seam"
        );
    }

    /// FR-062-AC-8: the checked-in list actually names
    /// `CheckCause::code` as the S4 seam location -- not just a doc claim
    /// above.
    #[ix_trace_rs::trace("TC-161", "FR-062-AC-8")]
    #[test]
    fn checked_in_locations_contains_check_causes_code() {
        assert!(checked_in_locations().contains(&SeamLocation {
            file: "fsl-semantics-check/src/check/refusal.rs".to_owned(),
            item: "CheckCause::code".to_owned(),
        }));
    }

    #[ix_trace_rs::trace("TC-161", "FR-063-AC-6")]
    #[test]
    fn checked_in_locations_contains_value_check_case_budget_seam() {
        assert!(checked_in_locations().contains(&SeamLocation {
            file: "fsl-replay-engine/src/value_check.rs".to_owned(),
            item: "ValueTarget::evaluate_with_case_budget".to_owned(),
        }));
    }

    /// FR-063-AC-6: the checked-in list has an entry for each of
    /// the five named categories, including the parser's leading-token-kind
    /// table, and `fsl-forms` has its own probe build so that entry is
    /// reachable (a list entry no build reports would fail `seam-probe`).
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-6")]
    #[test]
    fn checked_in_locations_cover_every_ac6_category() {
        let locations = checked_in_locations();
        let has = |file: &str, item: &str| {
            locations.contains(&SeamLocation {
                file: file.to_owned(),
                item: item.to_owned(),
            })
        };
        // S1: `FamilyKind` prefix arm.
        assert!(has(
            "fsl-semantics-check/src/family/mod.rs",
            "FamilyKind::catalog_code_prefix"
        ));
        // S6a: `evaluate_declaration`.
        assert!(has(
            "fsl-eval/src/value/expression/mod.rs",
            "evaluate_declaration"
        ));
        // S2: the parser's leading-token-kind table, and the check seam.
        assert!(has("fsl-forms/src/dispatch.rs", "dispatch"));
        assert!(has(
            "fsl-semantics-check/src/check/check/typing.rs",
            "Typer::infer_form"
        ));
        // S3: evaluator and lowering.
        assert!(has(
            "fsl-eval/src/value/expression/evaluate.rs",
            "Machine::apply_as"
        ));
        assert!(has(
            "fsl-semantics-check/src/check/lowering.rs",
            "Lowering::lower_node"
        ));
        // S4: a family `Cause` enum's `catalog_code()`.
        assert!(has(
            "fsl-semantics-check/src/check/refusal.rs",
            "CheckCause::code"
        ));
        // The forms table is reported by `fsl-forms`' own probe build.
        assert!(PROBE_BUILDS
            .iter()
            .any(|(package, flags)| *package == "fsl-forms" && flags.contains("seam_probe_forms")));
    }

    /// FR-507-AC-6 (TC-1302): a `Capability` variant with no applicable-family
    /// entry does not compile under `--cfg seam_probe`. The probe variant
    /// `Capability::__SeamProbe` has no row in `applies_to_declaration`, so
    /// the `fsl-semantics-check` probe build fails with `E0004` at exactly that
    /// function, while the same package builds clean with no probe cfg.
    /// Ignored in the default run; `make seam-probe` (in `CI_CHECKS`)
    /// selects and executes this test with `--ignored --exact`.
    #[ix_trace_rs::trace("TC-1302", "FR-507-AC-6")]
    #[test]
    #[ignore = "slow: runs under make seam-probe (CI_CHECKS)"]
    fn a_capability_variant_with_no_applicable_family_entry_does_not_compile() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask sits in the workspace root");
        let (normal_succeeded, normal_locations, normal_stderr) =
            build_and_collect_e0004(workspace_root, "fsl-semantics-check", "", None)
                .expect("the normal build runs");
        assert!(
            normal_succeeded,
            "the normal build compiles: {normal_stderr}"
        );
        assert!(normal_locations.is_empty(), "{normal_locations:?}");

        let (probe_succeeded, probe_locations, _) = build_and_collect_e0004(
            workspace_root,
            "fsl-semantics-check",
            "--cfg seam_probe",
            None,
        )
        .expect("the probe build runs");
        assert!(
            !probe_succeeded,
            "the probe variant has no applicability row"
        );
        assert!(
            probe_locations.contains(&SeamLocation {
                file: "fsl-semantics-check/src/check/capability.rs".to_owned(),
                item: "capability_applies_to_declaration".to_owned(),
            }),
            "{probe_locations:?}"
        );
    }

    /// F14: the checked-in key is the enclosing item, not a line number --
    /// resolving a line elsewhere inside the same function's body (not just
    /// its `match` keyword's own line) must still name that function.
    ///
    /// **Untagged (PR #262 review, coordinator round 3, finding 6).** This
    /// exercises `enclosing_item_name`, the F14 line-to-item-name helper --
    /// a real mechanism test, but not AC-6's subject (the checked-in list's
    /// category coverage), so it carries no `FR-063-AC-6` tag.
    #[test]
    fn enclosing_item_name_resolves_any_line_inside_the_function_body() {
        let source = r#"
            struct FamilyKind;
            impl FamilyKind {
                fn catalog_code_prefix(self) -> &'static str {
                    match self {
                        _ => "value",
                    }
                }
            }
        "#;
        // Line 5 is the `match` keyword's own line; line 6 is one line
        // into its body -- both resolve to the same enclosing method.
        assert_eq!(
            enclosing_item_name(source, 5).as_deref(),
            Some("FamilyKind::catalog_code_prefix")
        );
        assert_eq!(
            enclosing_item_name(source, 6).as_deref(),
            Some("FamilyKind::catalog_code_prefix")
        );
    }

    /// F14: a bare module-level function (no enclosing `impl`) resolves to
    /// its own unqualified name.
    ///
    /// **Untagged (PR #262 review, coordinator round 3, finding 6).** Same
    /// reason as `enclosing_item_name_resolves_any_line_inside_the_function_
    /// body` above: exercises the F14 helper, not AC-6's own subject.
    #[test]
    fn enclosing_item_name_resolves_a_bare_function() {
        let source = "fn free_function() {\n    let x = 1;\n}\n";
        assert_eq!(
            enclosing_item_name(source, 2).as_deref(),
            Some("free_function")
        );
    }

    /// F15: cargo's own `--offline` dependency-resolution failure is
    /// distinguished from a genuine compile failure by the literal `--offline`
    /// substring it always includes; ordinary rustc compile-error stderr
    /// does not contain that flag at all.
    #[test]
    fn offline_registry_unavailable_detects_cargos_own_offline_error() {
        assert!(offline_registry_unavailable(
            "error: failed to get `serde` as a dependency of package `xtask`\n\n\
             Caused by:\n  attempting to make an HTTP request, but --offline was specified\n"
        ));
        assert!(!offline_registry_unavailable(
            "error[E0308]: mismatched types\n --> src/lib.rs:1:1\n"
        ));
    }

    /// Cargo's real JSON diagnostic stream for a closed-enum probe, with
    /// an optional unrelated compile error. No dependencies or dev features
    /// are involved; the caller's existing target cache and job grant apply.
    fn native_probe_diagnostics(extra: &str) -> (tempfile::TempDir, String) {
        let directory = tempfile::tempdir().expect("native diagnostic fixture");
        fs::create_dir(directory.path().join("src")).unwrap();
        fs::write(
            directory.path().join("Cargo.toml"),
            "[package]\nname = \"seam-diagnostic-fixture\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[workspace]\n",
        )
        .unwrap();
        fs::write(
            directory.path().join("Cargo.lock"),
            "version = 4\n[[package]]\nname = \"seam-diagnostic-fixture\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        fs::write(
            directory.path().join("src/lib.rs"),
            format!(
                "#[deprecated] fn old() {{}}\npub enum Probe {{ A, B }}\n\
                 pub fn seam(value: Probe) {{ old(); match value {{ Probe::A => () }} }}\n{extra}\n"
            ),
        )
        .unwrap();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let target = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("target"));
        let target = if target.is_absolute() {
            target
        } else {
            root.join(target)
        };
        let output = Command::new(env!("CARGO"))
            .current_dir(directory.path())
            .args([
                "check",
                "--locked",
                "--offline",
                "--message-format=json",
                "--target-dir",
            ])
            .arg(target)
            .output()
            .expect("Cargo produces native JSON diagnostics");
        assert!(
            !output.status.success(),
            "the fixture must fail compilation"
        );
        (directory, String::from_utf8(output.stdout).unwrap())
    }

    fn native_messages(stdout: &str) -> Vec<serde_json::Value> {
        stdout
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|message| message["reason"] == "compiler-message")
            .map(|message| message["message"].clone())
            .collect()
    }

    #[trace("TC-161", "FR-063-AC-1")]
    #[test]
    fn native_e0004_and_warnings_preserve_the_exact_seam_location() {
        let (directory, stdout) = native_probe_diagnostics("");
        let messages = native_messages(&stdout);
        assert!(messages.iter().any(|message| message["level"] == "warning"));
        let locations = collect_e0004(directory.path(), "seam-diagnostic-fixture", &stdout, true)
            .expect("the genuine E0004 is the only error");
        assert_eq!(
            locations,
            BTreeSet::from([SeamLocation {
                file: "src/lib.rs".to_owned(),
                item: "seam".to_owned(),
            }])
        );
    }

    #[trace("TC-161", "FR-063-AC-1")]
    #[test]
    fn native_e0004_mixed_with_e0308_cannot_qualify_the_probe() {
        let (directory, stdout) = native_probe_diagnostics("pub fn wrong() -> u8 { true }");
        let messages = native_messages(&stdout);
        for code in ["E0004", "E0308"] {
            assert!(
                messages
                    .iter()
                    .any(|message| message["code"]["code"] == code),
                "{stdout}"
            );
        }
        let error = collect_e0004(directory.path(), "seam-diagnostic-fixture", &stdout, true)
            .expect_err("a mixed compiler failure is not seam evidence");
        assert_eq!(error.code(), crate::error::Code::SeamProbe);
        assert_eq!(error.exit_code(), 1);
        let Error::SeamProbeUnexpectedErrors {
            package,
            diagnostics,
        } = error
        else {
            panic!("the error must identify unrelated probe diagnostics");
        };
        assert_eq!(package, "seam-diagnostic-fixture");
        let errors = native_messages(&diagnostics);
        assert!(errors
            .iter()
            .any(|message| message["code"]["code"] == "E0308"));
        assert!(errors
            .iter()
            .all(|message| message["level"] == "error" && message["code"]["code"] != "E0004"));
    }

    #[trace("TC-161", "FR-063-AC-1")]
    #[test]
    fn native_errors_without_a_code_cannot_qualify_the_probe() {
        let (directory, stdout) =
            native_probe_diagnostics("compile_error!(\"unrelated probe fixture error\");");
        assert!(
            native_messages(&stdout)
                .iter()
                .any(|message| message["level"] == "error" && message["code"].is_null()),
            "{stdout}"
        );
        let error = collect_e0004(directory.path(), "seam-diagnostic-fixture", &stdout, true)
            .expect_err("an uncoded compiler error is not seam evidence");
        let Error::SeamProbeUnexpectedErrors { diagnostics, .. } = error else {
            panic!("the error must identify unrelated probe diagnostics");
        };
        assert!(native_messages(&diagnostics)
            .iter()
            .any(|message| message["level"] == "error" && message["code"].is_null()));
    }

    fn route_seam() -> SeamLocation {
        SeamLocation {
            file: "fsl-route/src/lib.rs".to_owned(),
            item: "same_kind".to_owned(),
        }
    }

    /// TC-161 step 4 (FR-063-AC-2): a probe arm added at the one seam of a
    /// single-seam build makes that build compile. The failure names the
    /// package and the seam's location as expected-but-missing, instead of
    /// stopping at the first build that compiled.
    #[test]
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-2")]
    fn a_probe_build_that_compiles_names_its_package_and_missing_location() {
        let checked_in = checked_in_locations();
        let everything_but_route: BTreeSet<SeamLocation> = checked_in
            .iter()
            .filter(|location| **location != route_seam())
            .cloned()
            .collect();
        let builds = [
            ProbeBuild {
                package: "filament-spec-language",
                succeeded: false,
                locations: everything_but_route,
            },
            ProbeBuild {
                package: "fsl-route",
                succeeded: true,
                locations: BTreeSet::new(),
            },
        ];
        let message = compare_probe_builds(&builds, &checked_in)
            .expect_err("a probe build that compiled fails the gate")
            .to_string();
        assert!(
            message.contains("the probe build of fsl-route succeeded"),
            "{message}"
        );
        assert!(
            message.contains(r#"expected-but-missing: [SeamLocation { file: "fsl-route/src/lib.rs", item: "same_kind" }]"#),
            "{message}"
        );
    }

    /// Every build failing with exactly the checked-in locations passes,
    /// and a location missing from a failing build is a mismatch.
    #[test]
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-1")]
    fn failing_builds_compare_their_union_against_the_checked_in_list() {
        let checked_in = checked_in_locations();
        let (route, rest): (BTreeSet<_>, BTreeSet<_>) = checked_in
            .iter()
            .cloned()
            .partition(|location| *location == route_seam());
        let builds = [
            ProbeBuild {
                package: "filament-spec-language",
                succeeded: false,
                locations: rest.clone(),
            },
            ProbeBuild {
                package: "fsl-route",
                succeeded: false,
                locations: route,
            },
        ];
        compare_probe_builds(&builds, &checked_in).expect("the union equals the list");
        let missing = [ProbeBuild {
            package: "filament-spec-language",
            succeeded: false,
            locations: rest,
        }];
        let message = compare_probe_builds(&missing, &checked_in)
            .expect_err("a checked-in location no build reported")
            .to_string();
        assert!(message.contains("fsl-route/src/lib.rs"), "{message}");
    }

    /// FR-063-AC-4: `xtask seam-probe` exits non-zero when the checked-in
    /// list and the actual `E0004` location set differ, and only zero when
    /// they are equal. `compare_probe_builds` is the function `run` (the
    /// CLI's own entry point) returns straight through as its `Result`, and
    /// `main` maps `Err` to `error.exit_code()` (non-zero for every
    /// `Code::SeamProbe` variant) and `Ok` to `ExitCode::SUCCESS` -- so this
    /// test exercises the exact function the exit code is derived from, with
    /// a concrete "one entry removed" checked-in list (this criterion's own
    /// text), not only an assertion that the tool "checks" the list.
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-4")]
    #[test]
    fn a_wrong_checked_in_list_maps_to_a_non_zero_exit_code() {
        let checked_in = checked_in_locations();
        let builds = [ProbeBuild {
            package: "filament-spec-language",
            succeeded: false,
            locations: checked_in.clone(),
        }];
        // Equal sets: zero exit (`Ok`, so `main` reaches `ExitCode::SUCCESS`
        // -- there is no `Error::exit_code()` to call at all).
        assert!(
            compare_probe_builds(&builds, &checked_in).is_ok(),
            "a build that reports exactly the checked-in set must not fail the gate"
        );
        // One entry removed from the checked-in list, with no change to
        // what the build reports (this criterion's own "concrete example"):
        // the reported set now has an entry the checked-in list lacks
        // (unexpected-but-present), so the gate must fail with a non-zero
        // exit.
        let mut wrong_checked_in = checked_in.clone();
        wrong_checked_in.remove(&route_seam());
        let error = compare_probe_builds(&builds, &wrong_checked_in)
            .expect_err("a checked-in list missing an entry the build reports must fail the gate");
        assert_eq!(error.code(), crate::error::Code::SeamProbe);
        assert_ne!(
            error.exit_code(),
            0,
            "a checked-in/build mismatch must exit non-zero, not zero"
        );

        // The other direction (PR #434 review, LOW-2): one entry added to
        // the checked-in list that no build reports (expected-but-missing).
        // The two directions are independent branches of the same `if` in
        // `compare_probe_builds`, so a checked-in list only ever missing an
        // entry (the case above) does not exercise this one.
        let mut over_checked_in = checked_in.clone();
        over_checked_in.insert(SeamLocation {
            file: "fsl-eval/src/value/expression/family.rs".to_owned(),
            item: "not_a_real_seam_function".to_owned(),
        });
        let error = compare_probe_builds(&builds, &over_checked_in)
            .expect_err("a checked-in list naming a location no build reports must fail the gate");
        assert_eq!(error.code(), crate::error::Code::SeamProbe);
        assert_ne!(
            error.exit_code(),
            0,
            "a checked-in/build mismatch must exit non-zero, not zero"
        );
    }

    /// The workspace's own member list, read from the root `Cargo.toml`'s
    /// `[workspace] members = [...]` array, so this test's file-walk always
    /// matches the real workspace instead of a hand-copied, driftable copy
    /// of it (PR #434 review, MED-1).
    fn workspace_members(workspace_root: &Path) -> Vec<String> {
        let manifest = workspace_root.join("Cargo.toml");
        let source =
            fs::read_to_string(&manifest).unwrap_or_else(|error| panic!("{manifest:?}: {error}"));
        let after_key = source
            .split_once("members")
            .unwrap_or_else(|| panic!("{manifest:?} names no `members` key"))
            .1;
        let list = after_key
            .split_once('[')
            .unwrap_or_else(|| panic!("{manifest:?}: `members` has no `[...]` array"))
            .1
            .split_once(']')
            .unwrap_or_else(|| panic!("{manifest:?}: `members` array is never closed"))
            .0;
        list.split(',')
            .map(str::trim)
            .filter(|entry| !entry.is_empty())
            .map(|entry| entry.trim_matches('"').to_owned())
            .collect()
    }

    /// FR-063-AC-3: nothing outside `xtask seam-probe`'s own build
    /// invocation can set the `seam_probe` cfg -- no `[features]` table
    /// entry, no build-script cfg/flag emission, no `.cargo/config.toml`
    /// `rustflags` key, and no
    /// cfg flag or Rust-flag setting in the Makefile or a CI workflow. A
    /// grep-shaped check over those specific files (this criterion's own
    /// text), not a proof that no code path anywhere could set the cfg: a
    /// `build.rs` added later, for instance, would need this check re-run,
    /// not exempt it from the pattern it greps for.
    ///
    /// Recognizes assignment spellings including `RUSTFLAGS :=`, `?=`,
    /// `+=`, `export RUSTFLAGS` and the dotted `build.rustflags` key.
    /// A test-name filter containing `seam_probe` sets no compiler cfg.
    /// `.cargo/config.toml` additionally bans
    /// any `rustflags` key at all, case-insensitively, whether or not it
    /// mentions `seam_probe` by name, matching this criterion's stronger
    /// "no rustflags key" rule for that one file.
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-3")]
    #[test]
    fn nothing_outside_xtask_seam_probe_can_set_the_seam_probe_cfg() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives one level below the workspace root");
        let members = workspace_members(workspace_root);
        assert!(
            members.len() >= 10,
            "workspace_members parsed suspiciously few members from Cargo.toml: {members:?}"
        );

        // Inspect build scripts for cfg/flag emissions. A version-only
        // script is not a probe setting; rustc-cfg and rustc-flags outputs
        // can inject one, including when the value is formatted at runtime.
        for member in &members {
            let build_rs = workspace_root.join(member).join("build.rs");
            if build_rs.is_file() {
                let source = fs::read_to_string(&build_rs)
                    .unwrap_or_else(|error| panic!("{}: {error}", build_rs.display()));
                let settings = probe_cfg_settings(&source, CommandFile::BuildScript);
                assert!(
                    settings.is_empty(),
                    "{} can set probe cfg outside xtask's own build invocation \
                     (FR-063-AC-3): {settings:?}",
                    build_rs.display()
                );
            }
        }

        // No `[features]` table entry named `seam_probe`/`seam-probe`: a
        // grep-shaped check over each member's own `Cargo.toml`, not a full
        // TOML parse (this criterion's own text), since a feature-table key
        // is spelled `name = [...]` at the start of a line regardless of
        // which `[features]` block it sits under.
        let feature_definition = |line: &str| -> bool {
            line.starts_with("seam_probe") || line.starts_with("seam-probe")
        };
        for member in &members {
            let manifest = workspace_root.join(member).join("Cargo.toml");
            let Ok(source) = fs::read_to_string(&manifest) else {
                continue;
            };
            for line in source.lines() {
                let trimmed = line.trim_start();
                if trimmed.starts_with('#') {
                    continue;
                }
                assert!(
                    !feature_definition(trimmed),
                    "{} defines a seam_probe/seam-probe feature (FR-063-AC-3): {line}",
                    manifest.display()
                );
            }
        }

        // `.cargo/config.toml`: no `seam_probe` token on any non-comment
        // line, and no `rustflags` key at all (case-insensitive, so it also
        // catches the dotted `build.rustflags` form) -- the only key that
        // could inject `--cfg seam_probe` process-wide.
        let cargo_config = workspace_root.join(".cargo/config.toml");
        if let Ok(source) = fs::read_to_string(&cargo_config) {
            for line in source.lines() {
                let trimmed = line.trim_start();
                if trimmed.starts_with('#') {
                    continue;
                }
                assert!(
                    !trimmed.contains("seam_probe"),
                    "{} mentions seam_probe (FR-063-AC-3): {line}",
                    cargo_config.display()
                );
                assert!(
                    !trimmed.to_lowercase().contains("rustflags"),
                    "{} sets a rustflags key (FR-063-AC-3): {line}",
                    cargo_config.display()
                );
            }
        }

        // The Makefile: no cfg flag or Rust-flag setting outside the
        // probe's own build invocation. A named test filter is harmless.
        let makefile = workspace_root.join("Makefile");
        let source =
            fs::read_to_string(&makefile).unwrap_or_else(|error| panic!("{makefile:?}: {error}"));
        let settings = probe_cfg_settings(&source, CommandFile::Makefile);
        assert!(
            settings.is_empty(),
            "{} sets probe cfg outside xtask's own build invocation \
             (FR-063-AC-3): {settings:?}",
            makefile.display()
        );

        // Every CI workflow: no cfg flag or Rust-flag setting.
        let workflows_dir = workspace_root.join(".github/workflows");
        let entries = fs::read_dir(&workflows_dir)
            .unwrap_or_else(|error| panic!("{workflows_dir:?}: {error}"));
        for entry in entries {
            let path = entry
                .unwrap_or_else(|error| panic!("{workflows_dir:?}: {error}"))
                .path();
            if path
                .extension()
                .is_none_or(|extension| extension != "yml" && extension != "yaml")
            {
                continue;
            }
            let source =
                fs::read_to_string(&path).unwrap_or_else(|error| panic!("{path:?}: {error}"));
            let settings = probe_cfg_settings(&source, CommandFile::Workflow);
            assert!(
                settings.is_empty(),
                "{} sets probe cfg (FR-063-AC-3): {settings:?}",
                path.display()
            );
        }
    }

    #[derive(Clone, Copy)]
    enum CommandFile {
        Makefile,
        Workflow,
        BuildScript,
    }

    fn probe_cfg_settings(source: &str, kind: CommandFile) -> Vec<String> {
        let source = match kind {
            CommandFile::Makefile | CommandFile::BuildScript => source.to_owned(),
            CommandFile::Workflow => fold_yaml_commands(source),
        };
        let sets_probe = |command: &str| {
            has_probe_cfg_setting(command)
                || matches!(kind, CommandFile::BuildScript)
                    && (command.contains("rustc-cfg") || command.contains("rustc-flags"))
        };
        let mut commands = Vec::new();
        let mut command = String::new();
        for line in source.lines() {
            if command.is_empty()
                && (line.trim_start().starts_with('#')
                    || matches!(kind, CommandFile::BuildScript)
                        && line.trim_start().starts_with("//"))
            {
                continue;
            }
            let continued = line.chars().rev().take_while(|c| *c == '\\').count() % 2 == 1;
            command.push_str(if continued {
                &line[..line.len() - 1]
            } else {
                line
            });
            if !continued {
                if sets_probe(&command) {
                    commands.push(std::mem::take(&mut command));
                }
                command.clear();
            }
        }
        if sets_probe(&command) {
            commands.push(command);
        }
        commands
    }

    #[trace("TC-161", "FR-063-AC-3")]
    #[test]
    fn build_scripts_may_report_versions_but_cannot_emit_cfg_or_flags() {
        assert!(probe_cfg_settings(
            r#"fn main() { println!("cargo:rustc-env=FSL_VERSION=0.1.0"); }"#,
            CommandFile::BuildScript,
        )
        .is_empty());
        for source in [
            r#"fn main() { println!("cargo:rustc-cfg=seam_probe"); }"#,
            r#"fn main() { println!("cargo::rustc-cfg={}", "seam_probe"); }"#,
            r#"fn main() { println!("cargo:rustc-flags=--cfg seam_probe"); }"#,
        ] {
            assert!(
                !probe_cfg_settings(source, CommandFile::BuildScript).is_empty(),
                "a build script may inject the probe: {source}"
            );
        }
    }

    // Fold YAML's block, plain and quoted scalar paragraphs before applying
    // shell continuation. Literal `|` scalars retain their command newlines.
    fn fold_yaml_commands(source: &str) -> String {
        let mut folded = String::new();
        let mut lines = source.lines().peekable();
        while let Some(line) = lines.next() {
            let trimmed = line.trim_start();
            folded.push_str(line);
            folded.push('\n');
            if trimmed.starts_with('#') {
                continue;
            }
            let Some((_, value)) = trimmed.split_once(':') else {
                continue;
            };
            let value = value.trim_start();
            if value.is_empty() {
                continue;
            }
            let block_scalar = value.starts_with('>') || value.starts_with('|');
            let folds_lines = !value.starts_with('|');
            let quoted_escape = value.starts_with('"');
            if !block_scalar {
                folded.pop();
            }
            let header_indent = line.len() - trimmed.len();
            let mut body = Vec::new();
            while lines.peek().is_some_and(|line| {
                line.trim().is_empty() || line.len() - line.trim_start().len() > header_indent
            }) {
                if let Some(line) = lines.next() {
                    body.push(line);
                }
            }
            let base_indent = body
                .iter()
                .filter(|line| !line.trim().is_empty())
                .map(|line| line.len() - line.trim_start().len())
                .min()
                .unwrap_or(0);
            let mut previous_more_indented = false;
            for line in body {
                if line.trim().is_empty() {
                    folded.push('\n');
                    previous_more_indented = false;
                    continue;
                }
                let more_indented =
                    block_scalar && line.len() - line.trim_start().len() > base_indent;
                let escaped_break = quoted_escape
                    && folded.chars().rev().take_while(|c| *c == '\\').count() % 2 == 1;
                if escaped_break {
                    folded.pop();
                } else if !folded.ends_with('\n') {
                    folded.push(
                        if folds_lines && !previous_more_indented && !more_indented {
                            ' '
                        } else {
                            '\n'
                        },
                    );
                }
                folded.push_str(line.get(base_indent..).unwrap_or(line));
                previous_more_indented = more_indented;
            }
            if !folded.ends_with('\n') {
                folded.push('\n');
            }
        }
        folded
    }

    fn has_probe_cfg_setting(line: &str) -> bool {
        let normalized = line.replace(['\'', '"'], "");
        let words: Vec<_> = normalized.split_whitespace().collect();
        let assignment_operator = |text: &str| {
            ["=", ":", "?=", "+="]
                .into_iter()
                .any(|operator| text.starts_with(operator))
        };
        words.iter().enumerate().any(|(index, word)| {
            let word = word.trim_end_matches([';', '\\']);
            if word == "--cfg=seam_probe"
                || (word == "--cfg"
                    && words
                        .get(index + 1)
                        .is_some_and(|next| next.trim_end_matches([';', '\\']) == "seam_probe"))
            {
                return true;
            }
            let lower = word.to_ascii_lowercase();
            ["rustflags", "build.rustflags", "cargo_encoded_rustflags"]
                .into_iter()
                .any(|key| {
                    let Some(assignment) = lower.strip_prefix(key) else {
                        return false;
                    };
                    if assignment_operator(assignment) {
                        return true;
                    }
                    assignment.is_empty()
                        && (words
                            .get(index + 1)
                            .is_some_and(|next| assignment_operator(next))
                            || index > 0 && words[index - 1] == "export")
                })
        })
    }

    #[trace("TC-161", "FR-063-AC-3")]
    #[test]
    fn cfg_setting_scan_distinguishes_flags_from_named_test_filters() {
        for setting in [
            "RUSTFLAGS := '--cfg seam_probe'",
            "export RUSTFLAGS",
            "RUSTFLAGS?=anything",
            "rustflags: ['anything']",
            "build.rustflags = ['anything']",
            "CARGO_ENCODED_RUSTFLAGS=anything",
            "rustc --cfg seam_probe src/lib.rs",
            "rustc --cfg=seam_probe src/lib.rs",
        ] {
            assert!(has_probe_cfg_setting(setting), "{setting}");
        }
        assert!(!has_probe_cfg_setting(
            "cargo test --locked --package xtask --lib seam_probe::tests::checked_in_locations_name_functions_that_hold_a_match"
        ));
        assert!(!has_probe_cfg_setting("cargo xtask seam-probe"));
    }

    #[trace("TC-161", "FR-063-AC-3")]
    #[test]
    fn cfg_setting_scan_joins_continued_and_folded_commands() {
        for (kind, source) in [
            (
                CommandFile::Makefile,
                "check:\n\trustc --cfg \\\n\t  seam_probe src/lib.rs\n",
            ),
            (
                CommandFile::Makefile,
                "check:\n\trustc \\\n\t  --cfg \\\n\t  seam_probe src/lib.rs\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: >-\n      rustc --cfg\n      seam_probe src/lib.rs\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: rustc --cfg\n      seam_probe src/lib.rs\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: \"rustc --cfg\n      seam_probe src/lib.rs\"\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: \"rustc --cfg \\\n      seam_probe src/lib.rs\"\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: |\n      rustc --cfg \\\n        seam_probe src/lib.rs\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: >\n      rustc --cfg \\\n        seam_probe src/lib.rs\n",
            ),
            (
                CommandFile::Workflow,
                "env:\n  RUSTFLAGS: >\n    --cfg\n    seam_probe\n",
            ),
        ] {
            assert!(!probe_cfg_settings(source, kind).is_empty(), "{source}");
        }
        for (kind, source) in [
            (
                CommandFile::Makefile,
                "check:\n\tcargo test --locked --package xtask --lib \\\n\t  seam_probe::tests::checked_in_locations_name_functions_that_hold_a_match\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: >\n      cargo test --locked --package xtask --lib\n      seam_probe::tests::checked_in_locations_name_functions_that_hold_a_match\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: >\n      echo --cfg\n\n      seam_probe\n",
            ),
            (
                CommandFile::Workflow,
                "steps:\n  - run: |\n      echo --cfg\n      seam_probe\n",
            ),
        ] {
            assert!(probe_cfg_settings(source, kind).is_empty(), "{source}");
        }
    }

    /// One closed enum's definition, parsed from `file`, asserting it
    /// carries no `#[non_exhaustive]` attribute (FR-063's own rule: such an
    /// attribute would let a cross-crate `match` over it accept a new
    /// variant through a forced `_` arm with no `E0004`, defeating the seam
    /// entirely).
    fn assert_enum_is_not_non_exhaustive(workspace_root: &Path, file: &str, name: &str) {
        assert_enum_file_is_not_non_exhaustive(&workspace_root.join(file), file, name);
    }

    /// [`assert_enum_is_not_non_exhaustive`] over an enum in the source file
    /// at `path`, reported as `file`.
    fn assert_enum_file_is_not_non_exhaustive(path: &Path, file: &str, name: &str) {
        let source = fs::read_to_string(path).unwrap_or_else(|error| panic!("{file}: {error}"));
        let parsed = syn::parse_file(&source).unwrap_or_else(|error| panic!("{file}: {error}"));
        let item_enum = parsed
            .items
            .iter()
            .find_map(|item| match item {
                syn::Item::Enum(item_enum) if item_enum.ident == name => Some(item_enum),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{file} names no enum {name}"));
        assert!(
            !item_enum
                .attrs
                .iter()
                .any(|attr| attr.path().is_ident("non_exhaustive")),
            "{file}::{name} carries #[non_exhaustive] (FR-063): a cross-crate match over it \
             could accept a new variant through a forced `_` arm with no E0004, defeating the \
             seam entirely"
        );
    }

    /// FR-063-AC-7 (second test): none of `FamilyKind`, the parsed form
    /// enum (`ExprNode`), the checked node enum (`NodeKind`; defined in
    /// `filament-checked` since QSL-1376), `Value`'s function family's own
    /// `Cause` (`CheckCause`) or `WrongSnapshotCause`
    /// (`ProtocolClauseSnapshot`'s own S4-shaped, not family-`Cause`, cause;
    /// defined in `filament-semantic-value`) carries `#[non_exhaustive]`.
    #[trace("TC-161", "FR-063-AC-7")]
    #[test]
    fn closed_enums_carry_no_non_exhaustive_attribute() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives one level below the workspace root");
        for (file, name) in [
            ("fsl-semantics-check/src/family/mod.rs", "FamilyKind"),
            ("fsl-forms/src/syntax.rs", "ExprNode"),
            ("fsl-semantics-check/src/check/refusal.rs", "CheckCause"),
        ] {
            assert_enum_is_not_non_exhaustive(workspace_root, file, name);
        }
        // `NodeKind` (FR-400) and `WrongSnapshotCause` (FR-401 S1) are
        // defined in shared leaves: read each source from the dependency
        // `cargo metadata` resolves, as `canonical_types` reads the leaves.
        let metadata = arch_lint::canonical_types::cargo_metadata(workspace_root)
            .expect("cargo metadata runs");
        let packages = arch_lint::canonical_types::packages(&metadata).expect("metadata reads");
        for (package, file, name) in [
            ("filament-checked", "node.rs", "NodeKind"),
            ("filament-semantic-value", "call.rs", "WrongSnapshotCause"),
        ] {
            let leaf = packages
                .iter()
                .find(|candidate| candidate.name == package)
                .unwrap_or_else(|| panic!("{package} is a resolved dependency"));
            let root = leaf
                .roots
                .first()
                .unwrap_or_else(|| panic!("{package} has a source root"));
            assert_enum_file_is_not_non_exhaustive(
                &root.join(file),
                &format!("{package}/src/{file}"),
                name,
            );
        }
    }

    /// Whether `attrs` deny `clippy::wildcard_enum_match_arm` or
    /// `clippy::match_wildcard_for_single_variants` (FR-063-AC-7's own
    /// either/or: whichever lint actually trips for the enum in question).
    fn denies_wildcard_arm(attrs: &[syn::Attribute]) -> bool {
        fn is_path(path: &syn::Path, segments: &[&str]) -> bool {
            path.segments.len() == segments.len()
                && path
                    .segments
                    .iter()
                    .zip(segments)
                    .all(|(segment, name)| segment.ident == name)
        }
        attrs.iter().any(|attr| {
            if !attr.path().is_ident("deny") {
                return false;
            }
            let mut found = false;
            let _ = attr.parse_nested_meta(|meta| {
                if is_path(&meta.path, &["clippy", "wildcard_enum_match_arm"])
                    || is_path(
                        &meta.path,
                        &["clippy", "match_wildcard_for_single_variants"],
                    )
                {
                    found = true;
                }
                Ok(())
            });
            found
        })
    }

    /// A `syn` walk finding the function or method named `target` (the same
    /// `Type::method`/bare-name shape [`SeamLocation::item`] and
    /// `enclosing_item_name` use), including a free function nested inside
    /// another function's body (`same_kind`, nested in `advertises_kind`),
    /// and recording its attributes.
    struct SeamFunctionAttrs<'t> {
        target: &'t str,
        current_impl_self: Option<String>,
        found: Option<Vec<syn::Attribute>>,
    }

    impl<'t, 'ast> Visit<'ast> for SeamFunctionAttrs<'t> {
        fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
            let previous = self
                .current_impl_self
                .replace(fsl_string_edge::impl_self_name(&node.self_ty));
            syn::visit::visit_item_impl(self, node);
            self.current_impl_self = previous;
        }

        fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
            if node.sig.ident == self.target {
                self.found = Some(node.attrs.clone());
            }
            syn::visit::visit_item_fn(self, node);
        }

        fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
            let name = match &self.current_impl_self {
                Some(self_ty) => format!("{self_ty}::{}", node.sig.ident),
                None => node.sig.ident.to_string(),
            };
            if name == self.target {
                self.found = Some(node.attrs.clone());
            }
            syn::visit::visit_impl_item_fn(self, node);
        }
    }

    /// FR-063-AC-7 (the real test, not the fixture below): a `match` at a
    /// seam that carries a `_ => unsupported(...)` fallback arm produces no
    /// `E0004` under `--cfg seam_probe`, so `xtask seam-probe` alone cannot
    /// catch it -- `cargo clippy`'s `clippy::wildcard_enum_match_arm` must be
    /// what catches it instead, which requires the lint actually be *denied*
    /// at every checked-in seam function, not merely provable to fire on some
    /// other, unrelated fixture. Walks every entry `checked_in_locations()`
    /// returns with `syn` and asserts each one's own function or method
    /// carries the deny.
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-7")]
    #[test]
    fn checked_in_seam_functions_deny_the_wildcard_lint() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives one level below the workspace root");
        for location in checked_in_locations() {
            let source = fs::read_to_string(workspace_root.join(&location.file))
                .unwrap_or_else(|error| panic!("{}: {error}", location.file));
            let parsed = syn::parse_file(&source)
                .unwrap_or_else(|error| panic!("{}: {error}", location.file));
            let mut visitor = SeamFunctionAttrs {
                target: &location.item,
                current_impl_self: None,
                found: None,
            };
            visitor.visit_file(&parsed);
            let attrs = visitor
                .found
                .unwrap_or_else(|| panic!("{location:?} names no function or method"));
            assert!(
                denies_wildcard_arm(&attrs),
                "{location:?} does not deny clippy::wildcard_enum_match_arm (or \
                 clippy::match_wildcard_for_single_variants): a `_ => unsupported(...)` \
                 fallback arm here would compile clean under both the normal build and \
                 --cfg seam_probe, invisible to every gate (FR-063-AC-7)"
            );
        }
    }

    /// Supporting evidence only, untagged: this fixture proves clippy's
    /// `clippy::wildcard_enum_match_arm` lint fires on a `_ => ...` fallback
    /// arm *in general*, on a standalone crate whose own `#![deny(...)]`
    /// enables the lint itself. It does not show the lint is actually
    /// enabled at any of this repository's own checked-in seam functions --
    /// `checked_in_seam_functions_deny_the_wildcard_lint` below is the real
    /// FR-063-AC-7 test for that, walking `checked_in_locations()` and
    /// asserting each one's own `#[deny(...)]`.
    #[test]
    fn a_reintroduced_wildcard_arm_trips_the_clippy_lint() {
        let dir = tempfile::tempdir().expect("a temp dir");
        fs::write(
            dir.path().join("Cargo.toml"),
            "[package]\nname = \"seam-probe-wildcard-fixture\"\nversion = \"0.1.0\"\n\
             edition = \"2021\"\n\n[workspace]\n",
        )
        .expect("write a fixture Cargo.toml");
        fs::create_dir_all(dir.path().join("src")).expect("create fixture src/");
        fs::write(
            dir.path().join("src/lib.rs"),
            "#![deny(clippy::wildcard_enum_match_arm)]\n\n\
             /// Stands in for one of FR-063's S1-S4 closed enums.\n\
             pub enum Sample {\n    A,\n    B,\n    C,\n}\n\n\
             /// A `_ => unsupported(...)`-shaped fallback arm (FR-063's own \
             forbidden shape): `clippy::wildcard_enum_match_arm`, not \
             `xtask seam-probe`, must be what catches this.\n\
             pub fn unsupported(value: Sample) -> i32 {\n    match value {\n        \
             Sample::A => 1,\n        _ => 0,\n    }\n}\n",
        )
        .expect("write a fixture src/lib.rs");
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
        let output = std::process::Command::new(cargo)
            .current_dir(dir.path())
            .args(["clippy", "--offline", "--message-format=json"])
            .env("CARGO_TARGET_DIR", dir.path().join("target"))
            .output()
            .expect("cargo clippy runs");
        assert!(
            !output.status.success(),
            "a reintroduced wildcard arm must fail clippy's deny, not compile cleanly"
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            stdout
                .lines()
                .any(|line| line.contains("clippy::wildcard_enum_match_arm")),
            "clippy::wildcard_enum_match_arm did not fire: {stdout}"
        );
    }

    /// FR-063-AC-5 (as corrected), part one: the real gate invokes
    /// `xtask seam-probe`. A grep-shaped check over the real `Makefile` --
    /// `ci:`'s own prerequisite list names `seam-probe`, and the
    /// `seam-probe:` target's own recipe runs the `xtask` binary's
    /// `seam-probe` subcommand -- not a stub of a Rust-level
    /// gate-target-list abstraction the merged spec presumed and that does
    /// not exist (the criterion's own correction). One-copy-deps (`make
    /// use-local`) moved the `cargo xtask` alias out of the tracked
    /// `.cargo/config.toml` (it now holds `make use-local`'s own
    /// `[patch]` tables instead), so the recipe now spells this out as
    /// `cargo run --package xtask --`.
    #[ix_trace_rs::trace("TC-161", "FR-063-AC-5")]
    #[test]
    fn the_full_gate_invokes_seam_probe() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask lives one level below the workspace root");
        let makefile = fs::read_to_string(workspace_root.join("Makefile"))
            .expect("read the workspace Makefile");
        let ci_line = makefile
            .lines()
            .find(|line| line.starts_with("CI_CHECKS :="))
            .expect("Makefile has the CI_CHECKS aggregate list");
        assert!(
            ci_line
                .split_whitespace()
                .any(|prereq| prereq == "seam-probe"),
            "CI_CHECKS does not name seam-probe as an internal prerequisite: {ci_line}"
        );
        let recipe_runs_xtask = makefile
            .lines()
            .skip_while(|line| !line.starts_with("seam-probe:"))
            .skip(1)
            .take_while(|line| line.starts_with('\t'))
            .any(|line| line.trim() == "cargo run --package xtask -- seam-probe");
        assert!(
            recipe_runs_xtask,
            "the seam-probe: target's own recipe does not run `cargo run --package xtask -- seam-probe`"
        );
    }

    /// Illustrates the general `make` mechanism `the_full_gate_invokes_
    /// seam_probe` above relies on -- a `.PHONY` aggregate target depending
    /// on a target whose recipe can fail propagates that failure to the
    /// aggregate's own exit -- on a minimal fixture `Makefile` with the
    /// real `ci:`/`seam-probe:` shape, not by running the real,
    /// several-minutes seam-probe build with a deliberately broken
    /// checked-in list.
    ///
    /// Untagged (PR #434 review, LOW-1): this fixture proves `make` itself
    /// propagates a prerequisite's failure in general, not that
    /// `xtask seam-probe`'s real exit code does so in this repository's
    /// real `Makefile` -- that is `the_full_gate_invokes_seam_probe`'s own
    /// grep-shaped check over the real prerequisite list and recipe, which
    /// is what backs FR-063-AC-5.
    #[test]
    fn a_failed_prerequisite_fails_the_aggregate_gate_target() {
        let dir = tempfile::tempdir().expect("a temp dir");
        fs::write(
            dir.path().join("Makefile"),
            ".PHONY: ci probe\nci: probe\nprobe:\n\ttest \"$$PROBE_OK\" = 1\n",
        )
        .expect("write a fixture Makefile");
        let failing = std::process::Command::new("make")
            .arg("-C")
            .arg(dir.path())
            .arg("ci")
            .env("PROBE_OK", "0")
            .output()
            .expect("make runs");
        assert!(
            !failing.status.success(),
            "a failed prerequisite must fail the aggregate gate target"
        );
        let passing = std::process::Command::new("make")
            .arg("-C")
            .arg(dir.path())
            .arg("ci")
            .env("PROBE_OK", "1")
            .output()
            .expect("make runs");
        assert!(
            passing.status.success(),
            "a succeeding prerequisite must not fail the aggregate gate target"
        );
    }

    /// FR-356-AC-10: a 100,000-deep or-pattern, built directly, is walked
    /// on a 512 KiB stack and its innermost variant recorded.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_100000_deep_or_pattern_records_its_variant_on_a_small_stack() {
        let variants = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut pattern: syn::Pat = syn::parse_quote!(Value::Innermost);
                for _ in 0..100_000 {
                    let mut cases = syn::punctuated::Punctuated::new();
                    cases.push(pattern);
                    cases.push(syn::parse_quote!(_));
                    pattern = syn::Pat::Or(syn::PatOr {
                        attrs: Vec::new(),
                        leading_vert: None,
                        cases,
                    });
                }
                // Leaked: syn's own `Drop` is recursive.
                let pattern: &'static syn::Pat = Box::leak(Box::new(pattern));
                let mut arms = ModelArms {
                    prefix: "Value",
                    variants: BTreeSet::new(),
                    wildcard: false,
                };
                arms.pattern(pattern);
                arms.variants
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(variants, BTreeSet::from(["Innermost".to_owned()]));
    }
}
