// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded sources generated from the parser's production table (QSL-2114).

use fsl_cst::Production;

/// A production and one complete source sentence that contains it.
#[derive(Clone, Debug)]
pub struct GeneratedSentence {
    /// The production this derivation targets.
    pub production: Production,
    /// The source text derived from the real grammar.
    pub source: String,
}

/// Pick a bounded grammar-derived sentence with fuzzer bytes.
pub fn from_bytes(data: &[u8]) -> GeneratedSentence {
    let derivations = fsl_cst::grammar::generate::covering_derivations();
    let index = data.first().copied().unwrap_or(0) as usize % derivations.len();
    let derivation = &derivations[index];
    GeneratedSentence {
        production: derivation.target,
        source: derivation.source.clone(),
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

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
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("agent-ix", "grammar-generator-test"),
            "swapped.native",
            invalid.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the source is read");
        assert!(!parsed.is_admissible());
        assert!(!parsed.diagnostics().is_empty());
        assert!(parsed
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.region.is_some()));
    }
}
