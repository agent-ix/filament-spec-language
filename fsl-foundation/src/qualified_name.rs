// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared nonempty qualified names, with explicit renderings for each syntax.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use filament_exact::Identifier;
use ix_trace_rs::implements;

/// A qualified name must contain one or more valid identifier segments.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, thiserror::Error)]
#[error("a qualified name is a non-empty sequence of identifiers")]
pub struct InvalidQualifiedName;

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
    pub fn parse(spelling: &str) -> Result<Self, InvalidQualifiedName> {
        let segments = spelling
            .split("::")
            .map(|part| Identifier::new(part).map_err(|_| InvalidQualifiedName))
            .collect::<Result<Vec<_>, _>>()?;
        Self::new(segments)
    }

    /// Construct a one-segment qualified name.
    #[implements("FR-065-AC-6", "FR-071-AC-3")]
    pub fn unqualified(name: impl AsRef<str>) -> Result<Self, InvalidQualifiedName> {
        Self::new(vec![
            Identifier::new(name.as_ref()).map_err(|_| InvalidQualifiedName)?
        ])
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

    use super::{InvalidQualifiedName, QualifiedName};

    #[test]
    #[trace("FR-065-AC-6", "FR-071-AC-3")]
    fn source_spelling_parses_and_renders_explicitly() {
        let name = QualifiedName::parse("module::function").unwrap();
        assert_eq!(name.render_double_colon(), "module::function");
        assert_eq!(name.render_dotted(), "module.function");
        assert_eq!(name.segments().len(), 2);
    }

    #[test]
    #[trace("FR-065-AC-6")]
    fn source_spelling_rejects_empty_or_invalid_segments() {
        for spelling in ["", "::function", "module::", "bad-name"] {
            assert_eq!(QualifiedName::parse(spelling), Err(InvalidQualifiedName));
        }
    }
}
