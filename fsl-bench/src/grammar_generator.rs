// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded sources generated from the parser's production table (QSL-2114),
//! and the oracle the `grammar_generated` fuzz target holds their S1-to-S4
//! compile outcomes to.

use filament_semantic_value::catalog::Category;
use fsl_cst::Production;
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{Code, Setting};
use fsl_replay::spine::{CompileRefusal, EmittedUnit, FrontEndFailure};

/// A production and one complete source sentence that contains it.
#[derive(Clone, Debug)]
pub struct GeneratedSentence {
    /// The production this derivation targets.
    pub production: Production,
    /// The source text derived from the real grammar.
    pub source: String,
}

/// Derive a bounded complete unit from the real grammar with fuzzer bytes.
///
/// The leading selector byte(s) pick the target production; later bytes steer
/// the grammar's choices, optional parts and repetition counts on the way, up to
/// production depth [`fsl_cst::grammar::generate::MAX_STEERED_DEPTH`]
/// (see [`fsl_cst::grammar::generate::steered_derivation`]).
pub fn from_bytes(data: &[u8]) -> GeneratedSentence {
    let derivation = fsl_cst::grammar::generate::steered_derivation(data);
    GeneratedSentence {
        production: derivation.target,
        source: derivation.source,
    }
}

/// How the S1-to-S4 compile answered a generated unit, as [`oracle`] reads it.
#[derive(Clone, Debug)]
pub enum Verdict {
    /// The unit compiled.
    Accepted,
    /// A stage refused the unit with its catalog code, at a source region.
    Refused {
        /// The refusal's catalog code.
        code: Code,
        /// The region of the unit the refusal concerns.
        region: SourceRegion,
    },
    /// A stage limit was reached; it names the setting that raises it
    /// (FR-255). FR-096 lets a limit's locus be absent where no producer can
    /// know one, so a limit is not required to carry a region.
    Limit {
        /// The setting that raises the limit.
        setting: Setting,
    },
}

/// An outcome the oracle does not admit: a refusal without a source region,
/// a source diagnostic without a region, a cancellation nobody asked for, or
/// an internal fault.
#[derive(Clone, Debug)]
pub struct OracleViolation(pub String);

/// Classify an S1-to-S4 outcome of [`crate::deep_input::DeepInput`]
/// compilation: `Ok` is accepted; a refusal must be typed (its catalog code)
/// and located (its own [`CompileRefusal::region`], and, for syntax
/// refusals, a region on every diagnostic); a reached limit must name its
/// setting. A cancellation (the driver never cancels) and an internal fault
/// (FR-275: never a refusal of the input), whether a
/// [`StageFailure::Fault`] or a refusal whose code is an internal failure,
/// are violations.
pub fn oracle(outcome: &Result<EmittedUnit, FrontEndFailure>) -> Result<Verdict, OracleViolation> {
    let refusal = match outcome {
        Ok(_) => return Ok(Verdict::Accepted),
        Err(StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _)) => {
            return Ok(Verdict::Limit {
                setting: limit.setting(),
            })
        }
        Err(StageFailure::Refused(refusal)) => &**refusal,
        Err(StageFailure::RefusedWithPayload(refusal, _)) => &***refusal,
        Err(stopped @ (StageFailure::Cancelled(_) | StageFailure::Fault(_))) => {
            return Err(OracleViolation(format!("not a refusal: {stopped:?}")))
        }
    };
    refused(refusal)
}

/// The verdict for a stage refusal, or why it is not a located typed one. A
/// refusal whose code is an internal failure (`RuntimeInvariant`,
/// `OutputFailure`) is an internal fault, which FR-275 says is never a
/// refusal of the input, so it is a violation even when located.
fn refused(refusal: &CompileRefusal) -> Result<Verdict, OracleViolation> {
    if let Some(limit) = refusal.limit() {
        return Ok(Verdict::Limit {
            setting: limit.setting(),
        });
    }
    if refusal.code().category() == Category::InternalFailure {
        return Err(OracleViolation(format!(
            "an internal fault reported as a {:?} refusal: {refusal:?}",
            refusal.stage()
        )));
    }
    if let CompileRefusal::SourceDiagnostics { diagnostics } = refusal {
        if let Some(unlocated) = diagnostics.iter().find(|item| item.region.is_none()) {
            return Err(OracleViolation(format!(
                "a source diagnostic has no region: {unlocated:?}"
            )));
        }
    }
    match refusal.region() {
        Some(region) => Ok(Verdict::Refused {
            code: refusal.code(),
            region: region.clone(),
        }),
        None => Err(OracleViolation(format!(
            "a {:?} refusal has no region: {refusal:?}",
            refusal.stage()
        ))),
    }
}

/// Compile `source` through the S1-to-S4 spine compile (parse, select, check
/// and package) the fuzz target uses, with every size and work limit raised
/// to fit it.
pub fn compile(
    source: &str,
    parser: &fsl_cst::ParserContext,
) -> Result<EmittedUnit, FrontEndFailure> {
    crate::deep_input::DeepInput {
        shape: crate::deep_input::Shape::Expression(Vec::new()),
        source: source.to_owned(),
    }
    .compile_with_context(parser)
}

#[cfg(test)]
mod tests {
    use super::{compile, from_bytes, oracle, Verdict};
    use fsl_cst::grammar::generate::steered_targets;
    use fsl_cst::Production;
    use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    /// The two little-endian selector bytes (the default grammar has more
    /// than 256 targets) that make [`from_bytes`] target `production`.
    fn selector(production: Production) -> Vec<u8> {
        let index = steered_targets()
            .iter()
            .position(|target| *target == production)
            .expect("a steered target");
        index_bytes(index)
    }

    /// The selector bytes of target `index`.
    fn index_bytes(index: usize) -> Vec<u8> {
        assert!(steered_targets().len() > 256);
        u16::try_from(index)
            .expect("two selector bytes")
            .to_le_bytes()
            .to_vec()
    }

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

    #[trace("TC-903")]
    #[test]
    fn every_default_grammar_production_has_a_generated_sentence() {
        let derivations = fsl_cst::grammar::generate::covering_derivations();
        let generated: std::collections::BTreeSet<_> =
            derivations.iter().map(|item| item.target).collect();
        let expected: Vec<_> = fsl_cst::Production::all()
            .iter()
            .filter(|production| **production != fsl_cst::Production::ExtensionDeclaration)
            .collect();
        assert_eq!(generated.len(), expected.len());
        assert!(expected
            .iter()
            .all(|production| generated.contains(production)));
        assert!(!derivations.is_empty());
        assert!(derivations
            .iter()
            .all(|item| item.source.len() <= 64 * 1024));
    }

    /// QSL-2114: every production of the default grammar is the target of
    /// some byte input, and some byte input makes the generator emit an
    /// admissible unit whose parsed CST contains it. As for
    /// `covering_derivations`, a target's own unit need not contain it in the
    /// CST: ambiguous alternatives (the state-graph and hyper-expression
    /// forms) derive source the parser reads through an earlier branch, so
    /// CST coverage is over every generated unit. `ExtensionDeclaration`
    /// exists only in a grammar with selected extension forms, which the
    /// default table these derivations walk does not have;
    /// `a_selected_extension_declaration_is_admitted` covers it.
    #[trace("TC-903")]
    #[test]
    fn every_production_has_a_generated_sentence() {
        let steering: [&[u8]; 4] = [&[], &[0; 16], &[1; 16], &[0x55; 16]];
        let mut targeted = BTreeSet::new();
        let mut covered = BTreeSet::new();
        for index in 0..steered_targets().len() {
            for steer in steering {
                let mut data = index_bytes(index);
                data.extend_from_slice(steer);
                let sentence = from_bytes(&data);
                targeted.insert(sentence.production);
                let parsed = parse(&sentence.source);
                if parsed.is_admissible() {
                    covered.extend(parsed.cst().nodes().iter().map(|node| node.production()));
                }
            }
        }
        let expected: Vec<_> = Production::all()
            .iter()
            .copied()
            .filter(|production| *production != Production::ExtensionDeclaration)
            .collect();
        let untargeted: Vec<_> = expected.iter().filter(|p| !targeted.contains(*p)).collect();
        let uncovered: Vec<_> = expected.iter().filter(|p| !covered.contains(*p)).collect();
        assert!(untargeted.is_empty(), "no input targets {untargeted:?}");
        assert!(
            uncovered.is_empty(),
            "no generated CST contains {uncovered:?}"
        );
    }

    /// QSL-2114: two inputs that differ only in the first steering byte
    /// derive different units for the same target.
    #[trace("TC-903")]
    #[test]
    fn distinct_inputs_reach_distinct_alternatives() {
        let mut same = Vec::new();
        for (index, target) in steered_targets().into_iter().enumerate() {
            let mut first = index_bytes(index);
            let mut second = first.clone();
            first.push(0);
            second.push(1);
            let (first, second) = (from_bytes(&first), from_bytes(&second));
            assert_eq!(first.production, target);
            assert_eq!(second.production, target);
            if first.source == second.source {
                same.push(target);
            }
        }
        assert!(same.is_empty(), "one choice byte changed nothing: {same:?}");
    }

    /// QSL-2114: an input that asks for every optional part and the most
    /// repetitions still yields a bounded unit for every target. Which cap
    /// does the bounding is not shown here: `fsl_cst::grammar::generate`'s
    /// own tests show that steering stops past `MAX_STEERED_DEPTH`.
    #[trace("TC-903")]
    #[test]
    fn steered_units_are_bounded() {
        let steer = vec![0xFF; 64 * 1024];
        for (index, target) in steered_targets().into_iter().enumerate() {
            let mut data = index_bytes(index);
            data.extend_from_slice(&steer);
            let sentence = from_bytes(&data);
            assert_eq!(sentence.production, target);
            assert!(
                sentence.source.len() <= 64 * 1024,
                "{target:?}: {} bytes",
                sentence.source.len()
            );
        }
    }

    #[trace("TC-903")]
    #[test]
    fn a_selected_extension_declaration_is_admitted() {
        let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\ndeploy Instance { by: true }";
        let forms =
            fsl_cst::ExtensionForms::new([fsl_cst::ExtensionProduction::new("deploy", ["by"])]);
        let parsed = fsl_cst::parse_with_extensions(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("agent-ix", "grammar-generator-test"),
            "extension.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
            &forms,
            &filament_exact::Cancel::new(),
        )
        .expect("the source is read");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        assert!(parsed
            .cst()
            .nodes()
            .iter()
            .any(|node| node.production() == fsl_cst::Production::ExtensionDeclaration));
    }

    #[trace("TC-903")]
    #[test]
    fn a_sentence_with_a_swapped_keyword_is_refused_at_a_token() {
        let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(): Boolean pure { false }";
        let invalid = source.replace("function", "functoin");
        let parsed = parse(&invalid);
        assert!(!parsed.is_admissible());
        assert!(!parsed.diagnostics().is_empty());
        assert!(parsed
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.region.is_some()));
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
    #[ignore = "QSL-4601: S3 refusals in `verify` and `synthesis` declarations (MissingQualifiedName, DuplicateVerificationStep) carry no region"]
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
    fn refused(
        refusal: fsl_replay::spine::CompileRefusal,
    ) -> Result<Verdict, super::OracleViolation> {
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
        assert!(matches!(
            oracle(&Err(failure)),
            Ok(Verdict::Limit {
                setting: Setting::S3WorkUnits
            })
        ));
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
        assert!(matches!(
            refused(refusal),
            Ok(Verdict::Limit {
                setting: Setting::S3WorkUnits
            })
        ));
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
}
