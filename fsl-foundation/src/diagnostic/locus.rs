// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-013 T-5 (DA-13): the foundation diagnostic locus, and the JSON
//! pointer its artifact and input variants carry.
//!
//! A stage converts its own position into a [`Locus`] when it emits a
//! diagnostic (ADR-011 §6.1): S0 to S2 name a [`SourceRegion`], S3 on names
//! a kernel [`Location`] tag, a wire reader names a pointer in the artifact
//! being read, and a command can name a caller-supplied input.

use alloc::{borrow::ToOwned, string::String};
use core::fmt;
use core::str::FromStr;

use filament_exact::Location;

use crate::source::provenance::{
    PackageSourceMap, RawSourceRef, SourceRegion, UnresolvedOccurrence,
};

/// ADR-013 T-5: where a diagnostic points.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Locus {
    /// An O-07 source region, used by S0 to S2.
    Region(SourceRegion),
    /// The kernel location tag (node id and occurrence key, O-12), used
    /// from S3 on and resolved to regions through the package source map
    /// when rendered ([`Locus::regions`]).
    Occurrence(Location),
    /// A JSON pointer into the artifact being read, used by wire readers.
    Artifact {
        /// The FR-001 identity of that artifact.
        identity: RawSourceRef,
        /// The pointer into that artifact.
        pointer: JsonPointer,
    },
    /// A position in a caller-named input that is not an FR-001 artifact.
    Input {
        /// The operand exactly as the caller wrote it.
        operand: String,
        /// The member file relative to a directory operand, when present.
        member: Option<String>,
        /// The RFC 6901 pointer into the input, when present.
        pointer: Option<JsonPointer>,
    },
}

/// FSpec FR-461's rendering of a position: a source region as the source's
/// identity and its byte range, an occurrence as its role, ordinal and
/// node id, an artifact as its pointer, and an input as its caller
/// operand and position.
impl fmt::Display for Locus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Region(region) => write!(
                f,
                "source identity `{}` bytes {}..{}",
                region.source().identity(),
                region.start(),
                region.end()
            ),
            Self::Occurrence(location) => write_occurrence(f, location),
            Self::Artifact { pointer, .. } => write!(f, "artifact at `{pointer}`"),
            Self::Input {
                operand,
                member,
                pointer,
            } => {
                write!(f, "input `{operand}`")?;
                if let Some(member) = member {
                    write!(f, " member `{member}`")?;
                }
                if let Some(pointer) = pointer {
                    write!(f, " at `{pointer}`")?;
                }
                Ok(())
            }
        }
    }
}

/// An occurrence in words: its role and ordinal, then its node by the node
/// key's bounded debug summary (ordinal and direct segment count). The key alone does not tell a
/// declared node from a derived one (both have all-text paths, FSpec FR-322),
/// so the node is never presented as a declared name.
fn write_occurrence(f: &mut fmt::Formatter<'_>, location: &Location) -> fmt::Result {
    write!(
        f,
        "the {} occurrence {} of node `{:?}`",
        location.occurrence().role(),
        location.occurrence().ordinal(),
        location.node()
    )
}

/// Why a [`Locus`] names no source region.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UnresolvedLocus {
    /// The occurrence tag did not resolve through the package source map.
    #[error(transparent)]
    Occurrence(#[from] UnresolvedOccurrence),
    /// The locus names an artifact position, which no source region
    /// denotes.
    #[error("an artifact locus names no source region")]
    Artifact,
    /// The locus names a caller input position, which no source region
    /// denotes.
    #[error("an input locus names no source region")]
    Input,
}

impl Locus {
    /// The position in words, with an occurrence's node spelled completely
    /// under `spelling`'s bounds. [`Display`](core::fmt::Display) names that node
    /// by its bounded debug summary instead, since a formatter has no bounds.
    ///
    /// # Errors
    /// The kernel stop when the node or its spelling exceeds a bound.
    pub fn render(
        &self,
        spelling: &crate::diagnostic::Spelling<'_>,
    ) -> Result<String, filament_exact::Stop> {
        match self {
            Self::Occurrence(location) => Ok(alloc::format!(
                "the {} occurrence {} of node `{}`",
                location.occurrence().role(),
                location.occurrence().ordinal(),
                spelling.key(location.node())?
            )),
            other => Ok(alloc::string::ToString::to_string(other)),
        }
    }

    /// The source regions this locus denotes: a region locus is its own
    /// region, and an occurrence locus resolves through `map` (ADR-013
    /// T-5). Artifact and input loci name no source region.
    pub fn regions<'a>(
        &'a self,
        map: &'a PackageSourceMap,
    ) -> Result<&'a [SourceRegion], UnresolvedLocus> {
        match self {
            Self::Region(region) => Ok(core::slice::from_ref(region)),
            Self::Occurrence(location) => Ok(map.resolve(location)?),
            Self::Artifact { .. } => Err(UnresolvedLocus::Artifact),
            Self::Input { .. } => Err(UnresolvedLocus::Input),
        }
    }
}

/// An RFC 6901 JSON pointer: empty (the whole document) or a sequence of
/// `/`-prefixed reference tokens in which `~` is only ever `~0` or `~1`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct JsonPointer(String);

/// Why text is not an RFC 6901 JSON pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InvalidJsonPointer {
    /// A non-empty pointer does not start with `/`.
    #[error("a non-empty JSON pointer starts with '/'")]
    MissingLeadingSlash,
    /// A `~` at this byte offset is not followed by `0` or `1`.
    #[error("'~' at byte {0} is not followed by '0' or '1'")]
    BadEscape(usize),
}

impl JsonPointer {
    /// The empty pointer: the whole document.
    pub fn root() -> Self {
        Self(String::new())
    }

    /// Reserve storage for an already bounded pointer before appending tokens.
    pub fn try_reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), alloc::collections::TryReserveError> {
        self.0.try_reserve_exact(additional)
    }

    /// This pointer extended by one object member name, escaped per RFC
    /// 6901 (`~` as `~0`, `/` as `~1`).
    #[must_use]
    pub fn key(mut self, key: &str) -> Self {
        self.0.push('/');
        for character in key.chars() {
            match character {
                '~' => self.0.push_str("~0"),
                '/' => self.0.push_str("~1"),
                other => self.0.push(other),
            }
        }
        self
    }

    /// The pointer's text, exactly as parsed.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl FromStr for JsonPointer {
    type Err = InvalidJsonPointer;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::validate(text)?;
        Ok(Self(text.to_owned()))
    }
}

impl TryFrom<String> for JsonPointer {
    type Error = InvalidJsonPointer;

    fn try_from(text: String) -> Result<Self, Self::Error> {
        Self::validate(&text)?;
        Ok(Self(text))
    }
}

impl JsonPointer {
    fn validate(text: &str) -> Result<(), InvalidJsonPointer> {
        if !text.is_empty() && !text.starts_with('/') {
            return Err(InvalidJsonPointer::MissingLeadingSlash);
        }
        let bytes = text.as_bytes();
        for (at, byte) in bytes.iter().enumerate() {
            if *byte == b'~' && !matches!(bytes.get(at + 1), Some(b'0' | b'1')) {
                return Err(InvalidJsonPointer::BadEscape(at));
            }
        }
        Ok(())
    }
}

impl fmt::Display for JsonPointer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;
    use alloc::vec;
    use filament_exact::{Origin, PathSegment};
    use ix_trace_rs::trace;

    use super::*;
    use crate::source::provenance::{occurrence_key, RawSourceRef};
    use filament_semantic_value::provenance::OccurrenceKey;

    fn region(start: u64, end: u64) -> SourceRegion {
        SourceRegion::new(RawSourceRef::new("a", "u").unwrap(), start, end).unwrap()
    }

    fn origin(ordinal: u64) -> Origin {
        crate::test_context::origin("expression", ordinal)
    }

    /// QSL-4593: an occurrence locus names its role, its ordinal and its node by
    /// the node id, with no `Debug` rendering. A declared node, a derived node
    /// (whose path is all text too), a node that repeats a path at ordinal 1
    /// and a derived node with an operand node each print distinctly.
    #[test]
    fn an_occurrence_locus_names_its_node_by_its_id() {
        let (bounds, storage) = crate::test_context::context();
        let spelling = crate::diagnostic::Spelling::new(&bounds, &storage);
        let text = |path: vec::Vec<PathSegment>, ordinal: u64, role: &str, occurrence: u64| {
            Locus::Occurrence(crate::test_context::location(
                crate::test_context::node_key("p", path, ordinal).unwrap(),
                crate::test_context::origin(role, occurrence),
            ))
            .render(&spelling)
            .unwrap()
        };
        let point = || PathSegment::Text("Point".into());
        assert_eq!(
            text(vec![point()], 0, "declaration", 0),
            "the declaration occurrence 0 of node `p:[\"Point\",]:0`"
        );
        assert_eq!(
            text(vec![point()], 1, "declaration", 0),
            "the declaration occurrence 0 of node `p:[\"Point\",]:1`"
        );
        assert_eq!(
            text(
                vec![
                    PathSegment::Text("expression".into()),
                    PathSegment::Text("add".into())
                ],
                0,
                "expression",
                2
            ),
            "the expression occurrence 2 of node `p:[\"expression\",\"add\",]:0`"
        );
        let operand = crate::test_context::node_key("p", vec![point()], 0).unwrap();
        assert_eq!(
            text(
                vec![
                    PathSegment::Text("expression".into()),
                    PathSegment::Text("field".into()),
                    PathSegment::Node(operand),
                ],
                0,
                "expression",
                0
            ),
            "the expression occurrence 0 of node \
             `p:[\"expression\",\"field\",node(p:[\"Point\",]:0),]:0`"
        );
    }

    /// T-5: a region locus is its own region; an occurrence locus resolves
    /// through the source map to the regions its key maps, and refuses with
    /// the map's cause when the key is unmapped; artifact and input loci name
    /// no region.
    #[trace("TC-422", "FR-095-AC-5")]
    #[test]
    fn each_locus_variant_resolves_to_regions_by_its_own_rule() {
        let node =
            crate::test_context::node_key("test", vec![PathSegment::Text("9".into())], 0).unwrap();
        let map = PackageSourceMap::from_entries([(
            OccurrenceKey::new(node.clone(), origin(0)),
            vec![region(3, 8), region(12, 14)],
        )])
        .unwrap();
        assert_eq!(
            Locus::Region(region(1, 2)).regions(&map),
            Ok(&[region(1, 2)][..])
        );
        let located = Locus::Occurrence(crate::test_context::location(node.clone(), origin(0)));
        assert_eq!(
            located.regions(&map),
            Ok(&[region(3, 8), region(12, 14)][..])
        );
        let unmapped = crate::test_context::location(node, origin(1));
        assert_eq!(
            Locus::Occurrence(unmapped.clone()).regions(&map),
            Err(UnresolvedLocus::Occurrence(
                UnresolvedOccurrence::UnknownOccurrence(occurrence_key(&unmapped))
            ))
        );
        let artifact = Locus::Artifact {
            identity: RawSourceRef::new("test", "source-map").unwrap(),
            pointer: "/source_map/0".parse().unwrap(),
        };
        assert_eq!(artifact.to_string(), "artifact at `/source_map/0`");
        assert_eq!(artifact.regions(&map), Err(UnresolvedLocus::Artifact));
        let input = Locus::Input {
            operand: "./out/handoff".into(),
            member: Some("selection.json".into()),
            pointer: None,
        };
        assert_eq!(
            input.to_string(),
            "input `./out/handoff` member `selection.json`"
        );
        assert_eq!(input.regions(&map), Err(UnresolvedLocus::Input));
    }

    /// T-5's artifact pointer is RFC 6901: the empty pointer and escaped
    /// tokens parse; a pointer without a leading `/` or with a bare `~`
    /// refuses.
    #[trace("TC-422", "FR-095-AC-6")]
    #[test]
    fn json_pointers_follow_rfc_6901() {
        for text in ["", "/", "/source_map/0/regions", "/a~1b/c~0d"] {
            assert_eq!(text.parse::<JsonPointer>().unwrap().as_str(), text);
        }
        assert_eq!(
            "source_map".parse::<JsonPointer>(),
            Err(InvalidJsonPointer::MissingLeadingSlash)
        );
        assert_eq!(
            "/a~2b".parse::<JsonPointer>(),
            Err(InvalidJsonPointer::BadEscape(2))
        );
        assert_eq!(
            "/a~".parse::<JsonPointer>(),
            Err(InvalidJsonPointer::BadEscape(2))
        );
        let built = JsonPointer::root().key("lock").key("a/b~c");
        assert_eq!(built.as_str(), "/lock/a~1b~0c");
        assert_eq!(built.as_str().parse::<JsonPointer>(), Ok(built.clone()));
        assert_eq!(JsonPointer::root().as_str(), "");
    }
}
