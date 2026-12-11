// SPDX-License-Identifier: AGPL-3.0-or-later
//! The outcome diagnostics of a spine compile refusal. They are written in the
//! spine because they read [`CompileRefusal`].

use fsl_foundation::diagnostic::{Locus, RequestKind};

use super::CompileRefusal;
use crate::outcome::label::Operation;
use crate::outcome::locus::OutcomeLocus;
use crate::outcome::OutcomeDiagnostic;

impl OutcomeDiagnostic {
    /// The diagnostic of a spine compile refusal: its catalog code, cause,
    /// region and message.
    pub fn from_compile_refusal(refusal: &CompileRefusal) -> Self {
        if let CompileRefusal::Source(diagnostic) = refusal {
            return Self::project_source_diagnostic(diagnostic);
        }
        let mut diagnostic = Self::new(
            refusal.cause(),
            refusal.code().as_str(),
            refusal
                .region()
                .map(|region| OutcomeLocus::from(&Locus::Region(region.clone()))),
            refusal.to_string(),
        );
        if let Some(origin) = refusal.unbounded_parameter_origin() {
            diagnostic.locus = origin.map(|origin| OutcomeLocus::ImportedLocated {
                file: origin.path.clone(),
                source_identity: origin.artifact.clone(),
                span: origin.span,
            });
        }
        if let CompileRefusal::Forms { failure, .. } = refusal {
            match &failure.cause {
                fsl_forms::FormsCause::NoDispatchEntry {
                    construct,
                    text,
                    declaration,
                    profile,
                    ..
                }
                | fsl_forms::FormsCause::UnrepresentedConstruct {
                    construct,
                    text,
                    declaration,
                    profile,
                    ..
                } => {
                    diagnostic.construct = Some(construct.as_str().to_owned());
                    diagnostic.text = Some(text.to_string());
                    diagnostic.declaration = declaration.as_deref().map(str::to_owned);
                    diagnostic.profile = profile.as_deref().map(str::to_owned);
                }
                _ => {}
            }
        }
        diagnostic.with_selection(refusal.selection())
    }

    /// Project a compile refusal with the limit advice of the request the
    /// named operation takes: replay also names its `stage_limits` entry,
    /// every other operation only the CLI `--limit` option.
    pub(crate) fn from_compile_refusal_for_operation(
        operation: Operation,
        refusal: &CompileRefusal,
    ) -> Self {
        let diagnostic = Self::from_compile_refusal(refusal);
        Self::for_operation(operation, refusal, diagnostic)
    }

    /// Project every retained compile diagnostic with the limit advice of
    /// the request the named operation takes.
    pub(crate) fn from_compile_refusal_diagnostics_for_operation(
        operation: Operation,
        refusal: &CompileRefusal,
    ) -> Vec<Self> {
        refusal
            .outcome_diagnostics()
            .into_iter()
            .map(|diagnostic| Self::for_operation(operation, refusal, diagnostic))
            .collect()
    }

    fn for_operation(operation: Operation, refusal: &CompileRefusal, mut diagnostic: Self) -> Self {
        if operation == Operation::Replay && refusal.limit().is_some() {
            diagnostic.message = refusal.render_for(RequestKind::Replay);
        }
        diagnostic
    }
}
