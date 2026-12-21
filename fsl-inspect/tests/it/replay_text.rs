// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-865-AC-6 (TC-2963): `render_outcome` writes a replay outcome's
//! `replayed` result (FR-286) as one `result <index>: <arm> <settlement>` line
//! per entry after the header, and a refused replay with no `result` line.

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_inspect::{render_outcome, RenderForm, RenderSources};
use fsl_replay::{
    EvaluatedValue, InputArmResult, Operation, OutcomeDiagnostic, OutcomeDocument, RenderLimits,
    ReplayResult, ReplayResultVerdict, WitnessCheck,
};
use ix_trace_rs::trace;

fn text(document: &OutcomeDocument) -> String {
    let render_context = fsl_replay::test_support::FixtureContext::new();
    let rendered = render_outcome(
        document,
        RenderForm::Text,
        &RenderSources::from_sources(Vec::new()),
        RenderLimits::default(),
        &Cancel::new(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("the document renders");
    rendered.value().as_str().to_owned()
}

/// FR-865-AC-6: the replayed result renders one line per entry after the
/// header. The document is the one `OutcomeDocument::from_replay` builds from
/// a reproduced `input` replay.
#[test]
#[trace("TC-2963", "FR-865-AC-6")]
fn a_replay_outcome_renders_one_result_line_per_entry() {
    let success = ReplayResultVerdict::from_category(Category::Success);
    let arm = InputArmResult::settle(
        success,
        success,
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        WitnessCheck::Agrees(None),
        Vec::new(),
    );
    let document = OutcomeDocument::from_replay(&Ok(ReplayResult::Input(arm)));
    let text = text(&document);
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(
        lines,
        [
            "replay: success (exit 0) at stage replay",
            "result 0: input reproduced-without-witness"
        ],
        "{text}"
    );
}

/// FR-286-AC-21 and FR-865-AC-6: a refused replay has a null result and text
/// carries its refusal diagnostic without a result line.
#[test]
#[trace("TC-2963", "FR-286-AC-21", "FR-865-AC-6")]
fn a_refused_replay_outcome_has_no_result_line() {
    let document = OutcomeDocument::new(Operation::Replay, None, Category::Refusal)
        .with_diagnostics(vec![OutcomeDiagnostic::new(
            None,
            "invalid-request",
            None,
            "the request carries a clocks member",
        )]);
    assert!(!document.has_result());

    let rendered = text(&document);
    let lines: Vec<&str> = rendered.lines().collect();
    assert_eq!(lines[0], "replay: refusal (exit 20)");
    assert!(lines[1].contains("invalid-request:"), "{rendered}");
    assert!(
        !lines.iter().any(|line| line.starts_with("result")),
        "{rendered}"
    );
}
