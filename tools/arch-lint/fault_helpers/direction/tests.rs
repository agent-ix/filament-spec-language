// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures for the fault-module direction rule. Each rejected fixture holds
//! exactly one violation.

use std::{collections::BTreeSet, path::Path};

use ix_trace_rs::trace;

use super::{scan_source, scan_workspace, Report, Rule};

const FILE: &str = "fsl-example/src/fault.rs";

fn scan(path: &str, source: &str) -> Report {
    let mut report = Report::default();
    scan_source("fsl-example", Path::new(path), source, &mut report).expect("fixture parses");
    report
}

#[test]
#[trace("FR-059-AC-17")]
fn each_upward_form_is_reported_with_its_rule_line_and_path() {
    let fixtures: &[(&str, Rule, usize, &str)] = &[
        (
            "\nuse crate::check::CheckCause;",
            Rule::Upward,
            2,
            "crate::check::CheckCause",
        ),
        (
            "use crate::{\n    spine as s,\n};",
            Rule::Upward,
            2,
            "crate::spine",
        ),
        (
            "pub use crate::model::AdmissionFailure;",
            Rule::Upward,
            1,
            "crate::model::AdmissionFailure",
        ),
        (
            "fn f() -> crate::certificate::Halt { loop {} }",
            Rule::Upward,
            1,
            "crate::certificate::Halt",
        ),
        (
            "use super::execute::ReplayRefusal;",
            Rule::Upward,
            1,
            "super::execute::ReplayRefusal",
        ),
        (
            "use crate::ClauseRefusal;",
            Rule::Upward,
            1,
            "crate::ClauseRefusal",
        ),
        (
            "fn f(_: u8) {\n    let _ = fsl_replay::spine::run();\n}",
            Rule::Upward,
            2,
            "fsl_replay::spine::run",
        ),
        (
            "use filament_semantic_value::location::ExpressionLocation;",
            Rule::Upward,
            1,
            "filament_semantic_value::location::ExpressionLocation",
        ),
        (
            "fn f<T: ::fsl_package::Coded>() {}",
            Rule::Upward,
            1,
            "::fsl_package::Coded",
        ),
        (
            "fn f() { let _ = <u8 as crate::check::Coded>::code(); }",
            Rule::Upward,
            1,
            "crate::check::Coded::code",
        ),
        (
            "use fsl_foundation::diagnostic::*;",
            Rule::Glob,
            1,
            "fsl_foundation::diagnostic::*",
        ),
        (
            "extern crate fsl_replay;",
            Rule::ExternCrate,
            1,
            "fsl_replay",
        ),
        (
            "#[path = \"../check.rs\"]\nmod helper;",
            Rule::PathAttribute,
            1,
            "helper",
        ),
        ("fn f() { refuse!(); }", Rule::Macro, 1, "refuse"),
        (
            "fn f() -> String {\n    format!(\"{:?}\", crate::check::X)\n}",
            Rule::Upward,
            2,
            "crate::check::X",
        ),
        (
            "#[cfg_attr(unix, derive(crate::check::Coded))]\npub struct S;",
            Rule::Upward,
            1,
            "crate::check::Coded",
        ),
        (
            "#[diagnostic::on_unimplemented(note = crate::check::NOTE)]\npub trait T {}",
            Rule::Upward,
            1,
            "crate::check::NOTE",
        ),
    ];
    for (source, rule, line, path) in fixtures {
        let report = scan(FILE, source);
        let found: Vec<_> = report
            .violations
            .iter()
            .map(|v| (v.file.as_str(), v.rule, v.line, v.path.as_str()))
            .collect();
        assert_eq!(found, [(FILE, *rule, *line, *path)], "fixture: {source}");
    }
}

#[test]
#[trace("FR-059-AC-17")]
fn an_inline_fault_module_and_a_nested_file_are_held_to_the_rule() {
    for (path, source) in [
        (
            "fsl-example/src/bare.rs",
            "use crate::check::Allowed;\npub(crate) mod fault {\n    use crate::check::X;\n}",
        ),
        ("fsl-example/src/fault/inner.rs", "\n\nuse crate::check::X;"),
    ] {
        let report = scan(path, source);
        let found: Vec<_> = report
            .violations
            .iter()
            .map(|v| (v.rule, v.line, v.path.as_str()))
            .collect();
        assert_eq!(found, [(Rule::Upward, 3, "crate::check::X")], "{path}");
    }
}

#[test]
#[trace("FR-059-AC-17")]
fn permitted_forms_pass() {
    for (path, source) in [
        (
            FILE,
            r#"
            use alloc::sync::Arc;
            use core::fmt;
            use filament_semantic_value::catalog::InternalFault as FaultIdentity;
            use fsl_foundation::diagnostic;
            use ix_trace_rs::implements;

            #[derive(Clone, Debug)]
            pub struct Envelope {
                identity: FaultIdentity,
                source: Option<Arc<dyn core::error::Error + Send + Sync + 'static>>,
            }

            impl fmt::Display for Envelope {
                #[implements("FR-090-AC-28")]
                fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                    write!(formatter, "{}: {}", self.identity.stage(), self.identity.invariant())
                }
            }

            impl Envelope {
                pub const fn kernel(&self) -> Option<filament_exact::CheckedInvariantCause> {
                    self.identity.kernel_cause()
                }
            }

            pub(crate) fn identity(stage: &'static str, invariant: &'static str) -> FaultIdentity {
                FaultIdentity::new(stage, invariant)
            }

            pub(crate) fn with_source<E>(
                stage: &'static str,
                invariant: &'static str,
                source: E,
            ) -> diagnostic::FaultEnvelope
            where
                E: std::error::Error + Send + Sync + 'static,
            {
                diagnostic::FaultEnvelope::with_source(identity(stage, invariant), source)
            }

            pub(crate) fn stage_failure<R>(
                stage: &'static str,
                invariant: &'static str,
            ) -> diagnostic::StageFailure<R> {
                diagnostic::StageFailure::Fault(self::identity(stage, invariant))
            }

            pub(crate) fn own(invariant: &'static str) -> FaultIdentity {
                crate::fault::identity("example", invariant)
            }

            #[cfg(test)]
            mod tests {
                use crate::check::CheckCause;
            }

            #[cfg(test)]
            use crate::spine::RunRefusal;
            "#,
        ),
        (
            "fsl-example/src/fault.rs",
            "pub fn a() {}\nmod nested {\n    use super::a;\n    fn b() { super::a() }\n}",
        ),
        // Tool attributes and tool lint names are not paths to items.
        (
            FILE,
            r#"
            #[rustfmt::skip]
            #[clippy::msrv = "1.98"]
            #[allow(clippy::needless_pass_by_value, rustdoc::broken_intra_doc_links)]
            #[cfg_attr(unix, expect(clippy::too_many_lines, reason = "table"))]
            pub fn a() {}

            #[diagnostic::on_unimplemented(message = "no identity")]
            pub trait Named {}
            "#,
        ),
        // Not a fault module, so the rule does not read it.
        (
            "fsl-example/src/fault_backend.rs",
            "use crate::check::CheckCause;",
        ),
    ] {
        let report = scan(path, source);
        assert_eq!(report.violations, [], "{path}");
    }
}

/// After a crate split, a fault module must not reach another crate's fault
/// constructor, nor a second fault module of its own crate.
#[test]
#[trace("FR-059-AC-17")]
fn a_split_crate_fault_module_naming_another_fault_constructor_is_upward() {
    let fixtures: &[(&str, &str, usize, &str)] = &[
        (
            "fsl-example/src/fault.rs",
            "pub(crate) use fsl_semantics_value::fault::internal;",
            1,
            "fsl_semantics_value::fault::internal",
        ),
        (
            "fsl-example/src/model/fault.rs",
            "use filament_semantic_value::catalog::InternalFault;\n\
             pub(crate) fn clock(invariant: &'static str) -> InternalFault {\n    \
             fsl_semantics_value::fault::internal(\"clock\", invariant)\n}",
            3,
            "fsl_semantics_value::fault::internal",
        ),
        (
            "fsl-example/src/check/fault.rs",
            "use fsl_foundation::diagnostic::StageFailure;\n\
             fn stage<R>(invariant: &'static str) -> StageFailure<R> {\n    \
             StageFailure::Fault(crate::fault::internal(\"check\", invariant))\n}",
            3,
            "crate::fault::internal",
        ),
    ];
    for (path, source, line, upward) in fixtures {
        let report = scan(path, source);
        let found: Vec<_> = report
            .violations
            .iter()
            .map(|v| (v.file.as_str(), v.rule, v.line, v.path.as_str()))
            .collect();
        assert_eq!(found, [(*path, Rule::Upward, *line, *upward)], "{path}");
    }
}

#[test]
#[trace("FR-059-AC-18")]
fn every_workspace_fault_module_is_scanned_and_clean() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let report = scan_workspace(&root).expect("workspace scans");
    let expected: BTreeSet<String> = [
        "fsl-eval:fault",
        "fsl-foundation:diagnostic::fault",
        "fsl-inspect:fault",
        "fsl-replay-base:fault",
        "fsl-semantics-check:check::fault",
        "fsl-semantics-model:model::fault",
        "fsl-semantics-value:fault",
    ]
    .map(str::to_owned)
    .into();
    assert_eq!(report.modules, expected);
    assert_eq!(report.violations, []);
}
