// SPDX-License-Identifier: AGPL-3.0-or-later
//! The generated-unit oracle's behaviour (QSL-2114): the S1-to-S4 compile of
//! generated and mutated units is classified as accepted, a located typed
//! refusal, a stated limit, or an oracle violation.

use fsl_bench::grammar_generator::{compile, from_bytes, oracle, OracleViolation, Verdict};
use fsl_cst::grammar::generate::steered_targets;
use fsl_cst::Production;
use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
use fsl_foundation::Setting;
use ix_trace_rs::trace;

/// The parse of `source` at default limits.
fn parse(source: &str) -> fsl_cst::ParsedSource {
    fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "grammar-generator-test"),
        "generated.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source is read")
}

/// The two little-endian selector bytes (the default grammar has more
/// than 256 targets) that make [`from_bytes`] target `production`.
fn selector(production: Production) -> Vec<u8> {
    let index = steered_targets()
        .iter()
        .position(|target| *target == production)
        .expect("a steered target");
    let index = u16::try_from(index).expect("two selector bytes");
    index.to_le_bytes().to_vec()
}

/// QSL-2114: a generated unit with its leading `language` keyword
/// swapped is refused by the S1-to-S4 compile, and the oracle classifies the
/// outcome as a typed refusal located in the source.
#[trace("TC-903")]
#[test]
fn a_generated_sentence_with_a_swapped_keyword_is_a_located_refusal() {
    let parser = fsl_cst::ParserContext::new();
    for steer in [0u8, 1, 0x55, 0xFF] {
        for production in [Production::FunctionDeclaration, Production::CompleteUnit] {
            let mut data = selector(production);
            data.extend([steer; 3]);
            let sentence = from_bytes(&data);
            let invalid = sentence.source.replacen("language", "langauge", 1);
            assert_ne!(invalid, sentence.source, "{}", sentence.source);
            match oracle(&compile(&invalid, &parser)) {
                Ok(Verdict::Refused { region, .. }) => {
                    assert!(region.end() <= u64::try_from(invalid.len()).unwrap())
                }
                other => panic!("{other:?}\n{invalid}"),
            }
        }
    }
}

/// QSL-2114: every outcome of a spread of generated units is accepted,
/// a located typed refusal or a stated limit.
#[trace("TC-903")]
#[test]
fn generated_units_meet_the_oracle() {
    let parser = fsl_cst::ParserContext::new();
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    for round in 0..512 {
        let data: Vec<u8> = (0..2 + round % 200)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state.to_le_bytes()[0]
            })
            .collect();
        let sentence = from_bytes(&data);
        if let Err(violation) = oracle(&compile(&sentence.source, &parser)) {
            panic!("{violation:?}\n{}", sentence.source);
        }
    }
}

/// The oracle refuses a refusal that names no source region.
#[trace("TC-903")]
#[test]
fn an_unlocated_refusal_is_an_oracle_violation() {
    let failure = fsl_foundation::diagnostic::StageFailure::Refused(Box::new(
        fsl_replay::spine::CompileRefusal::Omitted(Vec::new()),
    ));
    assert!(oracle(&Err(failure)).is_err());
}

/// A source diagnostic of the generator's swapped-keyword unit: real,
/// with a region.
fn located_diagnostic() -> fsl_cst::CompleteDiagnostic {
    let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunctoin f using v(): Boolean pure { false }";
    let diagnostic = parse(source).diagnostics()[0].clone();
    assert!(diagnostic.region.is_some());
    diagnostic
}

/// The oracle's verdict for a stage refusal `refusal`.
fn refused(refusal: fsl_replay::spine::CompileRefusal) -> Result<Verdict, OracleViolation> {
    oracle(&Err(StageFailure::Refused(Box::new(refusal))))
}

/// A cancellation is a violation: the driver never cancels.
#[trace("TC-903")]
#[test]
fn a_cancellation_is_an_oracle_violation() {
    let failure = StageFailure::Cancelled(filament_exact::CancelCause::Requested);
    assert!(oracle(&Err(failure)).is_err());
}

/// An internal fault is a violation (FR-275).
#[trace("TC-903")]
#[test]
fn an_internal_fault_is_an_oracle_violation() {
    let failure = StageFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
        "fsl-bench",
        "grammar-generator-oracle-test",
    ));
    assert!(oracle(&Err(failure)).is_err());
}

/// A reached stage limit is admitted, naming its setting.
#[trace("TC-903")]
#[test]
fn a_stage_limit_is_admitted_with_its_setting() {
    let failure = StageFailure::Limit(LimitExceeded::new(Setting::S3WorkUnits, 4096, 4097));
    match oracle(&Err(failure)) {
        Ok(Verdict::Limit { setting }) => assert_eq!(setting, Setting::S3WorkUnits),
        other => panic!("expected an admitted limit, got {other:?}"),
    }
}

/// A refusal that reports a limit is admitted as that limit even with
/// no region (FR-096).
#[trace("TC-903")]
#[test]
fn an_unlocated_limit_refusal_is_admitted_with_its_setting() {
    let refusal = fsl_replay::spine::CompileRefusal::Limit(LimitExceeded::new(
        Setting::S3WorkUnits,
        4096,
        4097,
    ));
    assert!(refusal.limit().is_some());
    assert!(refusal.region().is_none());
    match refused(refusal) {
        Ok(Verdict::Limit { setting }) => assert_eq!(setting, Setting::S3WorkUnits),
        other => panic!("expected an admitted limit, got {other:?}"),
    }
}

/// Several syntax diagnostics must all be located, not just the first
/// one the refusal's own region reads.
#[trace("TC-903")]
#[test]
fn a_later_unlocated_source_diagnostic_is_an_oracle_violation() {
    let located = located_diagnostic();
    let mut unlocated = located.clone();
    unlocated.region = None;
    let refusal = fsl_replay::spine::CompileRefusal::SourceDiagnostics {
        diagnostics: vec![located, unlocated],
    };
    assert!(refusal.region().is_some());
    assert!(refused(refusal).is_err());
}

/// A located refusal whose code is an internal failure is an internal
/// fault, never a refusal of the input (FR-275).
#[trace("TC-903")]
#[test]
fn a_located_internal_failure_refusal_is_an_oracle_violation() {
    let region = located_diagnostic().region;
    let refusal = fsl_replay::spine::CompileRefusal::Import {
        refusal: fsl_replay::spine::ImportRefusal::UnnamedImport,
        region,
    };
    assert_eq!(refusal.code(), fsl_foundation::Code::RuntimeInvariant);
    assert!(refusal.region().is_some());
    assert!(refused(refusal).is_err());
}

/// A well-formed unit is accepted by the compile and the oracle.
#[trace("TC-903")]
#[test]
fn a_valid_unit_is_accepted() {
    let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(): Boolean pure { false }";
    let outcome = compile(source, &fsl_cst::ParserContext::new());
    match oracle(&outcome) {
        Ok(Verdict::Accepted) => {}
        other => panic!("expected the unit to be accepted, got {other:?}"),
    }
}

/// An oracle violation names why the outcome is not admitted.
#[trace("TC-903")]
#[test]
fn an_oracle_violation_carries_its_reason() {
    let failure = StageFailure::Cancelled(filament_exact::CancelCause::Requested);
    let violation: OracleViolation =
        oracle(&Err(failure)).expect_err("a cancellation is a violation");
    assert!(
        violation.reason.contains("not a refusal"),
        "{}",
        violation.reason
    );
}
