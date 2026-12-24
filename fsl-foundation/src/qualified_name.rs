// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared nonempty qualified names, with explicit renderings for each syntax.

use alloc::borrow::ToOwned;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use filament_exact::{Bounds, Identifier, SemanticStop, Stop, StorageBudget};
use ix_trace_rs::implements;

/// A qualified name must contain one or more valid identifier segments.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, thiserror::Error)]
#[error("a qualified name is a non-empty sequence of identifiers")]
pub struct InvalidQualifiedName;

/// Why a qualified name could not be built: it is invalid, or the kernel
/// stopped while admitting a segment. A stop is never a verdict on the name.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum QualifiedNameError {
    /// The spelling is not a non-empty sequence of identifiers.
    #[error(transparent)]
    Invalid(#[from] InvalidQualifiedName),
    /// The kernel stopped before the spelling was decided.
    #[error("admitting a name segment stopped: {0:?}")]
    Stopped(Stop),
}

/// One identifier segment under the caller's bounds.
fn identifier(
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Identifier, QualifiedNameError> {
    Identifier::construct(text.to_owned(), bounds, storage).map_err(|stop| match stop {
        Stop::Semantic(SemanticStop::InvalidIdentifier) => InvalidQualifiedName.into(),
        other => QualifiedNameError::Stopped(other),
    })
}

/// A nonempty sequence of identifier segments.
///
/// filament:canonical
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct QualifiedName(Vec<Identifier>);

impl QualifiedName {
    /// Construct a qualified name from validated identifier segments.
    #[implements("FR-065-AC-6", "FR-071-AC-3")]
    pub fn new(segments: Vec<Identifier>) -> Result<Self, InvalidQualifiedName> {
        if segments.is_empty() {
            Err(InvalidQualifiedName)
        } else {
            Ok(Self(segments))
        }
    }

    /// Parse the source spelling that separates identifiers with `::`.
    #[implements("FR-065-AC-6")]
    pub fn parse(
        spelling: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, QualifiedNameError> {
        let segments = spelling
            .split("::")
            .map(|part| identifier(part, bounds, storage))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self::new(segments)?)
    }

    /// Construct a one-segment qualified name.
    #[implements("FR-065-AC-6", "FR-071-AC-3")]
    pub fn unqualified(
        name: impl AsRef<str>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, QualifiedNameError> {
        Ok(Self::new(vec![identifier(
            name.as_ref(),
            bounds,
            storage,
        )?])?)
    }

    /// The identifier segments, in declared order.
    #[implements("FR-071-AC-3")]
    pub fn segments(&self) -> &[Identifier] {
        &self.0
    }

    /// This name's segment when it contains exactly one identifier.
    #[implements("FR-071-AC-3")]
    pub fn as_unqualified(&self) -> Option<&str> {
        match self.0.as_slice() {
            [name] => Some(name.as_str()),
            _ => None,
        }
    }

    /// Render the source spelling with `::` separators.
    #[implements("FR-065-AC-6")]
    pub fn render_double_colon(&self) -> String {
        self.0
            .iter()
            .map(Identifier::as_str)
            .collect::<Vec<_>>()
            .join("::")
    }

    /// Render the replay spelling with `.` separators.
    #[implements("FR-071-AC-3")]
    pub fn render_dotted(&self) -> String {
        self.0
            .iter()
            .map(Identifier::as_str)
            .collect::<Vec<_>>()
            .join(".")
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::{QualifiedName, QualifiedNameError};
    use crate::test_context::context;

    #[test]
    #[trace("FR-065-AC-6", "FR-071-AC-3")]
    fn source_spelling_parses_and_renders_explicitly() {
        let (bounds, storage) = context();
        let name = QualifiedName::parse("module::function", &bounds, &storage).unwrap();
        assert_eq!(name.render_double_colon(), "module::function");
        assert_eq!(name.render_dotted(), "module.function");
        assert_eq!(name.segments().len(), 2);
    }

    #[test]
    #[trace("FR-065-AC-6")]
    fn source_spelling_rejects_empty_or_invalid_segments() {
        let (bounds, storage) = context();
        for spelling in ["", "::function", "module::", "bad-name"] {
            assert_eq!(
                QualifiedName::parse(spelling, &bounds, &storage),
                Err(QualifiedNameError::Invalid(super::InvalidQualifiedName))
            );
        }
    }
}
