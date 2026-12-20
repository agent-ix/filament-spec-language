// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-984 (TC-2780): an indexed read is refused by where it is written; a
//! non-hyper temporal clause refuses it at S3 (exit 21), a function body at
//! S1 (exit 20), and a hyper clause admits it.

use filament_exact::Cancel;
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{self, DependencyInput, ParseRequest, SpineLimits};
use fsl_replay::OutcomeDocument;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile c = \"filament.temporal.infinite-trace/v1\";\n";

fn parse_document(text: &str) -> OutcomeDocument {
    let source = SourceIdentity::new("agent-ix", "test:indexed-read");
    let result = spine::parse(
        &ParseRequest {
            source: &source,
            path: "indexed-read.native",
            bytes: text.as_bytes(),
        },
        SpineLimits::default().source,
        &Cancel::new(),
    );
    OutcomeDocument::from_parse(&result)
}

fn check_document(text: &str) -> OutcomeDocument {
    let source = SourceIdentity::new("agent-ix", "test:indexed-read");
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "indexed-read.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &Cancel::new(),
    )
    .expect("the source parses")
    .into_value();
    let (bounds, storage) = (fixture_bounds(), fixture_storage());
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        bounds,
        storage,
    )
    .expect("no model is selected")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            bounds,
            storage,
        ),
    );
    OutcomeDocument::from_check(&checked)
}

/// FR-984-AC-1: a non-hyper temporal clause refuses `@` at S3, exit 21.
#[trace("TC-2780", "FR-984-AC-1", "FSpec-TC-1003", "FSpec-FR-501-AC-2")]
#[test]
fn an_indexed_read_in_a_non_hyper_temporal_clause_refuses_at_s3() {
    let text = format!(
        "{HEADER}record R {{ l: Integer; }}\n\
         temporal T using c over (v: R) on origin {{ always holds(v.l @ a) }}\n"
    );
    let document = check_document(&text);
    assert_eq!(document.category().exit_code(), 21);
    let diagnostic = &document.diagnostics()[0];
    assert_eq!(diagnostic.code(), "unsupported_construct");
    assert_eq!(diagnostic.cause(), Some("expression-form"));
    assert!(diagnostic.message().contains("hyper"));
}

/// FR-984-AC-2: in a function body `@` is a syntax error at S1, exit 20.
#[trace("TC-2780", "FR-984-AC-2")]
#[test]
fn an_indexed_read_in_a_function_body_is_a_syntax_error() {
    let text = format!("{HEADER}function f using v(x: Integer): Integer pure {{ x @ a }}\n");
    let document = parse_document(&text);
    assert_eq!(document.category().exit_code(), 20);
    let diagnostic = &document.diagnostics()[0];
    assert_eq!(diagnostic.code(), "invalid_syntax");
    assert_eq!(diagnostic.cause(), Some("unexpected-token"));
}

/// FR-984-AC-3: a hyper clause over behaviours admits two indexed reads.
#[trace("TC-2780", "FR-984-AC-3")]
#[test]
fn a_hyper_clause_admits_indexed_reads() {
    let text = format!(
        "{HEADER}model V = \"acme/vault\";\n\
         hyper NI using c over behaviours (v: V::Vault) forall trace a of V forall trace b of V \
         {{ always holds(v.l @ a = v.l @ b) }}\n"
    );
    let document = parse_document(&text);
    assert_eq!(document.category().exit_code(), 0);
}
