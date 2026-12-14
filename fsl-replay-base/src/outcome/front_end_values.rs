// SPDX-License-Identifier: AGPL-3.0-or-later
//! The parse report and fence-check causes a command outcome reads.

use fsl_foundation::{Code, Diagnostic};

/// FR-663's report of a completed S1 parse, including a later S2 refusal.
#[derive(Clone, Debug)]
pub struct ParseReport {
    /// The source identity labels.
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    /// The display path supplied to the parse operation.
    pub path: String,
    /// Source byte count.
    pub bytes: usize,
    /// Effective limits under which S1 ran.
    pub limits: fsl_cst::SyntaxLimits,
    /// S1 token count.
    pub tokens: usize,
    /// S1 CST node count.
    pub nodes: usize,
    /// The parser steps taken and step budgets applied, summed over every
    /// parser engine run (FR-663). Lexer leaves are under `tokens`.
    pub parser_work: fsl_cst::ParserWork,
}

/// Internal operations on [`ParseReport`] used by higher replay layers.
#[doc(hidden)]
pub trait ParseReportExt: Sized {
    fn from_parsed(parsed: &fsl_cst::ParsedSource) -> Self;
}

impl ParseReportExt for ParseReport {
    fn from_parsed(parsed: &fsl_cst::ParsedSource) -> Self {
        Self {
            source: parsed.source().reference().clone(),
            path: parsed.source().path().to_owned(),
            bytes: parsed.source().text().len(),
            limits: parsed.effective_limits(),
            tokens: parsed.cst().tokens().len(),
            nodes: parsed.cst().nodes().len(),
            parser_work: parsed.parser_work(),
        }
    }
}

/// A failure of the original document before independent fence checking.
#[derive(Debug, thiserror::Error)]
pub enum FenceCheckCause {
    /// Quire extraction or source-map verification refused the document.
    #[error("{0}")]
    Extraction(Box<Diagnostic>),
}

impl FenceCheckCause {
    /// Stable catalog code of the document's extraction failure.
    pub fn code(&self) -> Code {
        match self {
            Self::Extraction(diagnostic) => diagnostic.code,
        }
    }
}
