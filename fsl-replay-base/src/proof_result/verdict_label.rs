// SPDX-License-Identifier: AGPL-3.0-or-later
//! The label, execution status and certificate checker a settled record names.
//! Data the envelopes carry; the settlements that produce them are above.

use filament_semantic_value::catalog::Category;

/// FSpec FR-360's result label.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ResultLabel {
    /// `proved`.
    Proved,
    /// `refuted`.
    Refuted,
    /// `inconclusive`.
    Inconclusive,
    /// `unsupported`.
    Unsupported,
    /// `failed`.
    Failed,
}

impl ResultLabel {
    /// The result's FSpec FR-360 spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Refuted => "refuted",
            Self::Inconclusive => "inconclusive",
            Self::Unsupported => "unsupported",
            Self::Failed => "failed",
        }
    }

    /// The ADR-013 O-16 category a backend's result settles in (FR-332,
    /// ADR-014 A-5): `proved` is success, `refuted` violation, `inconclusive`
    /// inconclusive, `unsupported` unsupported, `failed` with execution
    /// `resource-incomplete` incomplete, and every other `failed` an
    /// internal failure.
    pub fn category(self, execution: Execution) -> Category {
        match (self, execution) {
            (Self::Proved, _) => Category::Success,
            (Self::Refuted, _) => Category::Violation,
            (Self::Inconclusive, _) => Category::Inconclusive,
            (Self::Unsupported, _) => Category::Unsupported,
            (Self::Failed, Execution::ResourceIncomplete) => Category::Incomplete,
            (Self::Failed, Execution::Completed | Execution::Failed | Execution::Unsupported) => {
                Category::InternalFailure
            }
        }
    }
}

/// The record's execution status.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Execution {
    /// The method completed.
    Completed,
    /// A limit or a cancellation stopped it: `resource-incomplete`.
    ResourceIncomplete,
    /// The tool failed.
    Failed,
    /// The provider does not decide the item: `unsupported` (FSpec FR-241).
    Unsupported,
}

/// A qualified-core certificate checker of an EN-1 proof (FR-282).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateChecker {
    /// The independent hyper product-closure and component checker.
    ProductClosure,
    /// The EN-1 closure checker of a safety claim (ADR-018 PC-3).
    Closure,
    /// The SCC and ranking checker of a liveness claim (ADR-018 PC-4).
    Component,
    /// The EN-6 FR-245 zone-certificate checker.
    Zone,
    /// The EN-5 probability-certificate checker (FR-201).
    ProbabilityCertificate,
    /// The FR-314 Alethe checker of an SMT temporal proof.
    SmtProof,
}

impl CertificateChecker {
    /// The checker's FR-621 `certificate.checker` spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ProductClosure => "product-closure",
            Self::Closure => "en-1-closure",
            Self::Component => "scc-ranking",
            Self::Zone => "zone-certificate",
            Self::ProbabilityCertificate => "probability-certificate",
            Self::SmtProof => "smt-proof",
        }
    }
}

/// The record's truth (FSpec FR-242).
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Truth {
    /// The item holds.
    Satisfied,
    /// The item does not hold.
    Violated,
    /// Execution completed and the truth is still pending.
    Pending,
    /// No truth was settled.
    Unavailable,
}
