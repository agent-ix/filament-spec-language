// SPDX-License-Identifier: AGPL-3.0-or-later
//! The parse report and fence-check causes a command outcome reads.

use fsl_foundation::{Code, Diagnostic};
use ix_trace_rs::implements;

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
    /// FR-030: the original document is over one of its extraction limits.
    #[error("{0}")]
    OriginalLimit(OriginalLimit),
}

impl FenceCheckCause {
    /// Stable catalog code of the document's extraction failure.
    pub fn code(&self) -> Code {
        match self {
            Self::Extraction(diagnostic) => diagnostic.code,
            Self::OriginalLimit(_) => Code::ResourceExhausted,
        }
    }

    /// The typed catalog cause, where the failure has one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::Extraction(_) => None,
            Self::OriginalLimit(limit) => Some(limit.cause()),
        }
    }
}

/// FR-030's original-document limit reached before extraction, with the
/// actual value and the configured one. Its code stays `resource_exhausted`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OriginalLimit {
    /// The document has more bytes than the extraction byte limit.
    SourceBytes {
        /// The document's bytes.
        actual: usize,
        /// The configured limit, used as given.
        maximum: usize,
    },
    /// The document has more lines than the extraction line limit.
    Lines {
        /// The document's lines, including the trailing empty line, or
        /// absence if the source index cannot locate its end.
        actual: Option<usize>,
        /// The configured limit, used as given.
        maximum: usize,
    },
}

impl OriginalLimit {
    /// The shared intake catalog variant for this whole-document limit.
    const fn intake_limit(self) -> fsl_semantics::model::normalize::IntakeLimit {
        use fsl_semantics::model::normalize::IntakeLimit;
        match self {
            Self::SourceBytes { .. } => IntakeLimit::SourceBytes,
            Self::Lines { .. } => IntakeLimit::Lines,
        }
    }

    /// The typed cause tag of this limit.
    #[implements("FR-255-AC-1")]
    pub const fn cause(self) -> &'static str {
        match self {
            Self::SourceBytes { .. } | Self::Lines { .. } => "intake-limit-exceeded",
        }
    }

    /// The check limit that raises this limit: its member of the check's
    /// extraction limits.
    #[implements("FR-255-AC-1")]
    pub const fn setting(self) -> &'static str {
        self.intake_limit().setting().name()
    }

    /// The existing intake-limit projection for this whole-document size
    /// ceiling (FR-255 Behavior 1).
    #[implements("FR-255-AC-1")]
    pub fn catalog_fields(self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        use fsl_semantics::model::normalize::ModelRefusalCause;
        let (limit, bound, actual) = match self {
            Self::SourceBytes { actual, maximum } => (
                self.intake_limit(),
                u64::try_from(maximum).ok()?,
                u64::try_from(actual).ok()?,
            ),
            Self::Lines {
                actual: Some(actual),
                maximum,
            } => (
                self.intake_limit(),
                u64::try_from(maximum).ok()?,
                u64::try_from(actual).ok()?,
            ),
            Self::Lines { actual: None, .. } => return None,
        };
        ModelRefusalCause::IntakeLimitExceeded {
            limit,
            bound,
            actual,
        }
        .catalog_fields()
    }
}

impl core::fmt::Display for OriginalLimit {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            formatter,
            "{} ({}): ",
            Code::ResourceExhausted,
            self.cause()
        )?;
        match *self {
            Self::SourceBytes { actual, maximum } => write!(
                formatter,
                "original document has {actual} bytes, over the extraction byte limit {maximum}"
            )?,
            Self::Lines {
                actual: Some(actual),
                maximum,
            } => write!(
                formatter,
                "original document has {actual} lines, over the extraction line limit {maximum}"
            )?,
            Self::Lines {
                actual: None,
                maximum,
            } => write!(
                formatter,
                "original document's end has no line within the extraction line limit {maximum}"
            )?,
        }
        write!(formatter, "; raise the check limit `{}`", self.setting())
    }
}
