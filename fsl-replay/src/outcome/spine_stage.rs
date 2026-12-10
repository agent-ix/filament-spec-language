// SPDX-License-Identifier: AGPL-3.0-or-later
//! The compile stage a command-error envelope names.

/// The spine stage a compile refusal comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpineStage {
    /// S1: `fsl_cst::parse`.
    Source,
    /// S2: `fsl_forms::build_unit`.
    Forms,
    /// I1: `model::intake::admit_unit`.
    Intake,
    /// A model the unit selects whose package the request does not supply.
    Compile,
    /// The FR-091 assembler.
    Assembly,
    /// S3: `PackageDeclarations::check`.
    Check,
    /// S4: the v2 emitter.
    Emit,
}

impl SpineStage {
    /// The stage's name in the command-error envelope.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Forms => "forms",
            Self::Intake => "intake",
            Self::Compile => "compile",
            Self::Assembly => "assembly",
            Self::Check => "check",
            Self::Emit => "emit",
        }
    }
}
