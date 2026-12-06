// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230's place/v2 grammar. Declaration authentication belongs to the
//! checked-source and admitted-package adapters, not to decoded strings.

use decoding::{Access, Decoder};
use encoding::{IdentityEncoding, IdentityWriter};
use filament_canonical::{Encode, Limits, Node, NodeRef, Sink, Writer};
use filament_exact::Integer;
use ix_trace_rs::implements;

mod decoding;
mod encoding;
mod population;
pub use population::PopulationProjectionError;

/// A canonical nonnegative decimal string. No JSON number conversion occurs.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Decimal(String);

impl Decimal {
    /// Validate an exact decimal spelling, without imposing an integer ceiling.
    pub fn new(text: &str) -> Result<Self, IdentityError> {
        if text.is_empty()
            || (text.len() > 1 && text.starts_with('0'))
            || !text.bytes().all(|byte| byte.is_ascii_digit())
        {
            return Err(IdentityError::Malformed);
        }
        Ok(Self(text.to_owned()))
    }

    /// Copy the original admitted spelling under the caller's existing owner.
    /// No selector parsing, normalization or numeric conversion is repeated.
    ///
    /// # Errors
    /// The original caller denial or allocation failure before owned growth.
    #[implements("FR-230-AC-43", "FR-226-AC-13")]
    pub fn try_clone_with_budget(
        &self,
        budget: &mut (impl filament_exact::IntegerDecimalBudget + ?Sized),
    ) -> Result<Self, IdentityError> {
        encoding::copy_text(self.as_str(), &std::cell::RefCell::new(budget)).map(Self)
    }

    /// Format an actual native selector through the same original decimal
    /// writer, with its output admitted before allocation.
    ///
    /// # Errors
    /// The original caller denial or allocation failure before owned growth.
    #[implements("FR-230-AC-43", "FR-226-AC-13")]
    pub fn from_u64_with_budget(
        value: u64,
        budget: &mut (impl filament_exact::IntegerDecimalBudget + ?Sized),
    ) -> Result<Self, IdentityError> {
        encoding::unsigned(value, Some(&std::cell::RefCell::new(budget))).map(Self)
    }

    /// The canonical decimal spelling.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<u64> for Decimal {
    fn from(value: u64) -> Self {
        Self(value.to_string())
    }
}

impl TryFrom<&Integer> for Decimal {
    type Error = IdentityError;

    /// Retain an exact nonnegative selector without a machine-integer ceiling.
    /// The containing identity's encoder applies its canonical byte limit.
    fn try_from(value: &Integer) -> Result<Self, Self::Error> {
        if value.is_negative() {
            return Err(IdentityError::Malformed);
        }
        Ok(Self(value.to_string()))
    }
}

/// The original declaration scope, selected by provenance rather than route.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DeclarationScope {
    /// A declaration retaining its authenticated SourceOwner.
    Source {
        /// Original source authority.
        authority: String,
        /// Original source identity.
        identity: String,
        /// Original type or population declaration URI.
        declaration: String,
    },
    /// An admitted original Model declaration without a SourceOwner.
    Model {
        /// Selected model identity.
        identity: String,
        /// Original type or population declaration URI.
        declaration: String,
    },
}

/// Positional collection kinds; maps deliberately have no identity encoding.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CollectionKind {
    /// An ordered sequence with repetitions.
    Sequence,
    /// An unordered set.
    Set,
    /// An unordered collection with repetitions.
    Bag,
    /// An ordered set.
    OrderedSet,
}

impl CollectionKind {
    fn text(self) -> &'static str {
        match self {
            Self::Sequence => "sequence",
            Self::Set => "set",
            Self::Bag => "bag",
            Self::OrderedSet => "ordered-set",
        }
    }

    #[ix_trace_rs::string_edge]
    fn read(text: &str) -> Result<Self, IdentityError> {
        match text {
            "sequence" => Ok(Self::Sequence),
            "set" => Ok(Self::Set),
            "bag" => Ok(Self::Bag),
            "ordered-set" => Ok(Self::OrderedSet),
            _ => Err(IdentityError::Malformed),
        }
    }
}

/// An authenticated declaration's positional collection shape.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CollectionShape {
    /// The positional collection kind.
    pub kind: CollectionKind,
    /// Declared inclusive minimum.
    pub minimum: Decimal,
    /// Declared inclusive maximum, absent when unbounded.
    pub maximum: Option<Decimal>,
}

/// A wrapper on the selected clock carrier. The flat list avoids recursive
/// construction, encoding and dropping for deeply nested declared types.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CarrierLayer {
    /// One semantic optional-presence layer.
    Option,
    /// One positional collection layer.
    Collection(CollectionShape),
}

/// The alias-erased leaf of a selected clock-path carrier.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CarrierLeaf {
    /// The fixed validated native Clock leaf.
    Clock,
    /// A named non-alias carrier's original declaration.
    Declared(DeclarationScope),
    /// An anonymous tuple identified by the preceding typed path.
    Tuple,
    /// An anonymous union identified by the preceding typed path.
    Union,
    /// An anonymous record identified by the preceding typed path.
    Record,
}

/// A selected member or payload carrier, outermost wrapper first.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Carrier {
    /// The semantic wrapper layers, in declaration order.
    pub layers: Vec<CarrierLayer>,
    /// The alias-erased carrier leaf.
    pub leaf: CarrierLeaf,
}

/// One entry of the complete normalized typed path.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum PathEntry {
    /// A field retaining its original declaring scope and member URI.
    Field {
        /// The original declaring object or record scope.
        declaring: DeclarationScope,
        /// The original member URI, after declaration normalization.
        member: String,
        /// The selected declared member carrier.
        carrier: Carrier,
    },
    /// A tuple position, independent of source pN or selected tuple/N spelling.
    Tuple {
        /// Zero-based tuple position.
        position: Decimal,
        /// The selected payload carrier.
        carrier: Carrier,
    },
    /// A named union-case selection.
    Case {
        /// The declared case name.
        name: String,
        /// The selected payload carrier.
        carrier: Carrier,
    },
    /// A positional collection element.
    Collection {
        /// The declared collection shape.
        shape: CollectionShape,
        /// The selected element carrier.
        carrier: Carrier,
    },
    /// One semantic optional-presence layer on the selected path.
    Option,
}

/// A declared template contains no concrete runtime selector or allocation id.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct PlaceTemplate {
    /// Original declaring type/model scope.
    pub scope: DeclarationScope,
    /// The complete normalized typed path.
    pub path: Vec<PathEntry>,
}

/// A concrete positional selector tagged with its canonical path position.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SlotIndex {
    /// The position of the collection entry in the canonical typed path.
    pub path_position: Decimal,
    /// The nonnegative concrete positional selector.
    pub index: Decimal,
}

/// Decoded identity components. Their membership and provenance must still be
/// validated against the actual model's declared table and owner context.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct PlaceIdentity {
    /// Authenticated original population descriptor P.
    pub population: DeclarationScope,
    /// The owner's local key K.
    pub owner: String,
    /// Original scope S and complete typed path T.
    pub template: PlaceTemplate,
    /// The ordered tagged positional selectors J.
    pub indices: Vec<SlotIndex>,
}

/// A malformed identity or the existing canonical reader/writer's refusal.
#[derive(Debug, thiserror::Error)]
pub enum IdentityError<P: core::error::Error = core::convert::Infallible> {
    /// The original preparation policy refused the next operation.
    #[error(transparent)]
    Preparation(P),
    /// The text or decoded component shape violates the place/v2 grammar.
    #[error("malformed canonical clock-place identity")]
    Malformed,
    /// The shared canonical JSON writer refused, retaining its resource cause.
    #[error(transparent)]
    Canonical(#[from] filament_canonical::Error),
    /// The shared flat JSON reader refused, retaining its resource cause.
    #[error(transparent)]
    Read(#[from] filament_canonical::ReadError),
}

impl IdentityError {
    pub(super) fn prepare<P: core::error::Error>(self) -> IdentityError<P> {
        match self {
            Self::Malformed => IdentityError::Malformed,
            Self::Canonical(error) => IdentityError::Canonical(error),
            Self::Read(error) => IdentityError::Read(error),
            Self::Preparation(never) => match never {},
        }
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn position_with_preparation<
    B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized,
>(
    position: usize,
    budget: &mut B,
) -> Result<String, IdentityError> {
    encoding::position_prepared(position, &std::cell::RefCell::new(budget))
}

impl PlaceIdentity {
    /// Encode the complete canonical text under the caller's byte ceiling.
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub fn encode(&self, limits: Limits) -> Result<String, IdentityError> {
        encoding::encode::<dyn filament_exact::IntegerDecimalBudget>(self, limits, None)
    }

    /// Encode through the SAME original writer under the actual preparation
    /// owner's native work / initialized LEN / physical permission schedule.
    #[implements("FR-230-AC-43", "FR-226-AC-13")]
    pub(super) fn encode_with_preparation(
        &self,
        limits: Limits,
        budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized),
    ) -> Result<String, IdentityError> {
        encoding::encode_prepared(self, limits, &std::cell::RefCell::new(budget))
    }

    /// Decode only v2, preserving exact decimal strings and requiring a byte
    /// equal canonical round trip. Declaration admission is a separate check.
    #[ix_trace_rs::string_edge]
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub fn decode(text: &str, limits: Limits) -> Result<Self, IdentityError> {
        Decoder::new(decoding::Plain).decode(text, limits)
    }

    /// Decode with the original caller's work, initialization and allocation owner.
    ///
    /// # Errors
    /// The first original preparation refusal or canonical grammar error.
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub fn decode_with_budget<B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized>(
        text: &str,
        limits: Limits,
        budget: &mut B,
    ) -> Result<Self, IdentityError<crate::model::object_environment::ReferenceOriginProjectionError>>
    {
        let owner = std::cell::RefCell::new(budget);
        Decoder::new(decoding::Funded(&owner)).decode(text, limits)
    }

    fn validate_indices(&self) -> Result<(), IdentityError> {
        self.validate_indices_using(
            &mut || Ok(()),
            &mut |position| Ok(position.to_string()),
            &mut |left, right| Ok(left == right),
        )
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn validate_indices_using(
        &self,
        work: &mut impl FnMut() -> Result<(), IdentityError>,
        position_text: &mut impl FnMut(usize) -> Result<String, IdentityError>,
        equal: &mut impl FnMut(&str, &str) -> Result<bool, IdentityError>,
    ) -> Result<(), IdentityError> {
        work()?;
        if self.owner.is_empty() || self.template.path.is_empty() {
            return Err(IdentityError::Malformed);
        }
        let mut leaf = None;
        for step in self.template.path.iter().rev() {
            work()?;
            match step {
                PathEntry::Field { carrier, .. }
                | PathEntry::Tuple { carrier, .. }
                | PathEntry::Case { carrier, .. }
                | PathEntry::Collection { carrier, .. } => {
                    leaf = Some(&carrier.leaf);
                    break;
                }
                PathEntry::Option => {}
            }
        }
        if !matches!(leaf, Some(CarrierLeaf::Clock)) {
            return Err(IdentityError::Malformed);
        }
        let mut indices = self.indices.iter();
        for (position, entry) in self.template.path.iter().enumerate() {
            work()?;
            if matches!(entry, PathEntry::Collection { .. }) {
                let index = indices.next().ok_or(IdentityError::Malformed)?;
                if !equal(index.path_position.as_str(), &position_text(position)?)? {
                    return Err(IdentityError::Malformed);
                }
            }
        }
        work()?;
        if indices.next().is_some() {
            return Err(IdentityError::Malformed);
        }
        Ok(())
    }
}

fn check_bytes(required: usize, limits: Limits) -> Result<(), IdentityError> {
    let required = u64::try_from(required).unwrap_or(u64::MAX);
    if required > limits.max_bytes() {
        return Err(
            filament_canonical::Error::Limit(filament_canonical::LimitExceeded {
                kind: filament_canonical::LimitKind::CanonicalBytes,
                bound: limits.max_bytes(),
                required,
            })
            .into(),
        );
    }
    Ok(())
}

fn hex_digit(byte: u8) -> Result<u8, IdentityError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err(IdentityError::Malformed),
    }
}

fn string<'d>(node: NodeRef<'d>) -> Result<&'d str, IdentityError> {
    match node.node() {
        Node::String(text) => Ok(text),
        _ => Err(IdentityError::Malformed),
    }
}

impl DeclarationScope {
    #[ix_trace_rs::string_edge]
    #[implements("FR-230-AC-45")]
    fn read<A: decoding::Access>(
        node: NodeRef<'_>,
        reader: &Decoder<A>,
    ) -> Result<Self, IdentityError<A::Error>> {
        let parts = reader.array(node)?;
        Self::read_parts_using(
            &parts,
            |text| reader.copy(text),
            |left, right| reader.equal(left, right),
            |node| reader.string(node),
            || IdentityError::Malformed,
        )
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn read_parts_with<E: From<IdentityError>>(
        parts: &[NodeRef<'_>],
        copy: impl FnMut(&str) -> Result<String, E>,
    ) -> Result<Self, E> {
        Self::read_parts_using(
            parts,
            copy,
            |left, right| Ok(left == right),
            |node| string(node).map_err(Into::into),
            || IdentityError::<core::convert::Infallible>::Malformed.into(),
        )
    }

    #[implements("FR-230-AC-45")]
    fn read_parts_using<'d, E>(
        parts: &[NodeRef<'d>],
        mut copy: impl FnMut(&str) -> Result<String, E>,
        mut equal: impl FnMut(&str, &str) -> Result<bool, E>,
        mut text: impl FnMut(NodeRef<'d>) -> Result<&'d str, E>,
        malformed: impl FnOnce() -> E,
    ) -> Result<Self, E> {
        match parts {
            [tag, authority, identity, declaration] if equal(text(*tag)?, "source")? => {
                Ok(Self::Source {
                    authority: copy(text(*authority)?)?,
                    identity: copy(text(*identity)?)?,
                    declaration: copy(text(*declaration)?)?,
                })
            }
            [tag, identity, declaration] if equal(text(*tag)?, "model")? => Ok(Self::Model {
                identity: copy(text(*identity)?)?,
                declaration: copy(text(*declaration)?)?,
            }),
            _ => Err(malformed()),
        }
    }
}

impl Encode for DeclarationScope {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        encoding::plain(self, writer)
    }
}

impl IdentityEncoding for DeclarationScope {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn write_identity<W: IdentityWriter>(
        &self,
        writer: &mut W,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        match self {
            Self::Source {
                authority,
                identity,
                declaration,
            } => {
                writer.string("source")?;
                writer.string(authority)?;
                writer.string(identity)?;
                writer.string(declaration)?;
            }
            Self::Model {
                identity,
                declaration,
            } => {
                writer.string("model")?;
                writer.string(identity)?;
                writer.string(declaration)?;
            }
        }
        writer.end_array()
    }
}

impl CollectionShape {
    fn write_fields<W: IdentityWriter>(
        &self,
        writer: &mut W,
    ) -> Result<(), filament_canonical::Error> {
        writer.string(self.kind.text())?;
        writer.string(self.minimum.as_str())?;
        match &self.maximum {
            Some(maximum) => writer.string(maximum.as_str()),
            None => writer.null(),
        }
    }

    fn read<A: Access>(
        kind: NodeRef<'_>,
        minimum: NodeRef<'_>,
        maximum: NodeRef<'_>,
        decoder: &Decoder<A>,
    ) -> Result<Self, IdentityError<A::Error>> {
        Ok(Self {
            kind: CollectionKind::read(decoder.string(kind)?).map_err(IdentityError::prepare)?,
            minimum: decoder.decimal(decoder.string(minimum)?)?,
            maximum: if matches!(maximum.node(), Node::Null) {
                None
            } else {
                Some(decoder.decimal(decoder.string(maximum)?)?)
            },
        })
    }
}

impl Encode for Carrier {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        encoding::plain(self, writer)
    }
}

impl IdentityEncoding for Carrier {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn write_identity<W: IdentityWriter>(
        &self,
        writer: &mut W,
    ) -> Result<(), filament_canonical::Error> {
        for layer in &self.layers {
            writer.begin_array()?;
            match layer {
                CarrierLayer::Option => writer.string("option")?,
                CarrierLayer::Collection(shape) => {
                    writer.string("collection")?;
                    shape.write_fields(writer)?;
                }
            }
        }
        writer.begin_array()?;
        match &self.leaf {
            CarrierLeaf::Clock => writer.string("clock")?,
            CarrierLeaf::Declared(scope) => {
                writer.string("declared")?;
                scope.write_identity(writer)?;
            }
            CarrierLeaf::Tuple => writer.string("tuple")?,
            CarrierLeaf::Union => writer.string("union")?,
            CarrierLeaf::Record => writer.string("record")?,
        }
        writer.end_array()?;
        for _ in &self.layers {
            writer.end_array()?;
        }
        Ok(())
    }
}

impl Carrier {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    #[ix_trace_rs::string_edge]
    fn read<A: Access>(
        mut node: NodeRef<'_>,
        decoder: &Decoder<A>,
    ) -> Result<Self, IdentityError<A::Error>> {
        let mut layers = Vec::new();
        loop {
            decoder.work(1)?;
            let parts = decoder.array(node)?;
            let leaf = match parts.as_slice() {
                [tag, next] if decoder.string(*tag)? == "option" => {
                    decoder.push(&mut layers, CarrierLayer::Option)?;
                    node = *next;
                    continue;
                }
                [tag, kind, min, max, next] if decoder.string(*tag)? == "collection" => {
                    decoder.push(
                        &mut layers,
                        CarrierLayer::Collection(CollectionShape::read(
                            *kind, *min, *max, decoder,
                        )?),
                    )?;
                    node = *next;
                    continue;
                }
                [tag, scope] if decoder.string(*tag)? == "declared" => {
                    CarrierLeaf::Declared(DeclarationScope::read(*scope, decoder)?)
                }
                [tag] => match decoder.string(*tag)? {
                    "clock" => CarrierLeaf::Clock,
                    "tuple" => CarrierLeaf::Tuple,
                    "union" => CarrierLeaf::Union,
                    "record" => CarrierLeaf::Record,
                    _ => return Err(IdentityError::Malformed),
                },
                _ => return Err(IdentityError::Malformed),
            };
            return Ok(Self { layers, leaf });
        }
    }
}

struct Path<'a>(&'a [PathEntry]);

impl Encode for Path<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        encoding::plain(self, writer)
    }
}

impl IdentityEncoding for Path<'_> {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn write_identity<W: IdentityWriter>(
        &self,
        writer: &mut W,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        for entry in self.0 {
            writer.begin_array()?;
            match entry {
                PathEntry::Field {
                    declaring,
                    member,
                    carrier,
                } => {
                    writer.string("field")?;
                    declaring.write_identity(writer)?;
                    writer.string(member)?;
                    carrier.write_identity(writer)?;
                }
                PathEntry::Tuple { position, carrier } => {
                    writer.string("tuple")?;
                    writer.string(position.as_str())?;
                    carrier.write_identity(writer)?;
                }
                PathEntry::Case { name, carrier } => {
                    writer.string("case")?;
                    writer.string(name)?;
                    carrier.write_identity(writer)?;
                }
                PathEntry::Collection { shape, carrier } => {
                    writer.string("collection")?;
                    shape.write_fields(writer)?;
                    carrier.write_identity(writer)?;
                }
                PathEntry::Option => writer.string("option")?,
            }
            writer.end_array()?;
        }
        writer.end_array()
    }
}

impl PathEntry {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    #[ix_trace_rs::string_edge]
    fn read<A: Access>(
        node: NodeRef<'_>,
        decoder: &Decoder<A>,
    ) -> Result<Self, IdentityError<A::Error>> {
        decoder.work(1)?;
        let parts = decoder.array(node)?;
        match parts.as_slice() {
            [tag, declaring, member, carrier] if decoder.string(*tag)? == "field" => {
                Ok(Self::Field {
                    declaring: DeclarationScope::read(*declaring, decoder)?,
                    member: decoder.copy(decoder.string(*member)?)?,
                    carrier: Carrier::read(*carrier, decoder)?,
                })
            }
            [tag, position, carrier] if decoder.string(*tag)? == "tuple" => Ok(Self::Tuple {
                position: decoder.decimal(decoder.string(*position)?)?,
                carrier: Carrier::read(*carrier, decoder)?,
            }),
            [tag, name, carrier] if decoder.string(*tag)? == "case" => Ok(Self::Case {
                name: decoder.copy(decoder.string(*name)?)?,
                carrier: Carrier::read(*carrier, decoder)?,
            }),
            [tag, kind, min, max, carrier] if decoder.string(*tag)? == "collection" => {
                Ok(Self::Collection {
                    shape: CollectionShape::read(*kind, *min, *max, decoder)?,
                    carrier: Carrier::read(*carrier, decoder)?,
                })
            }
            [tag] if decoder.string(*tag)? == "option" => Ok(Self::Option),
            _ => Err(IdentityError::Malformed),
        }
    }
}

struct Indices<'a>(&'a [SlotIndex]);

impl Encode for Indices<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        encoding::plain(self, writer)
    }
}

impl IdentityEncoding for Indices<'_> {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    fn write_identity<W: IdentityWriter>(
        &self,
        writer: &mut W,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        for index in self.0 {
            writer.begin_array()?;
            writer.string("slot")?;
            writer.string(index.path_position.as_str())?;
            writer.string(index.index.as_str())?;
            writer.end_array()?;
        }
        writer.end_array()
    }
}

impl SlotIndex {
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    #[ix_trace_rs::string_edge]
    fn read<A: Access>(
        node: NodeRef<'_>,
        decoder: &Decoder<A>,
    ) -> Result<Self, IdentityError<A::Error>> {
        decoder.work(1)?;
        let parts = decoder.array(node)?;
        match parts.as_slice() {
            [tag, position, index] if decoder.string(*tag)? == "slot" => Ok(Self {
                path_position: decoder.decimal(decoder.string(*position)?)?,
                index: decoder.decimal(decoder.string(*index)?)?,
            }),
            _ => Err(IdentityError::Malformed),
        }
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const VECTOR: &str = "place/v2/5b22736f75726365222c2261222c2269222c2269783a2f2f692f63616c6c73225d/22632f6422/5b22736f75726365222c2261222c2269222c2269783a2f2f692f43225d/5b5b226669656c64222c5b22736f75726365222c2261222c2269222c2269783a2f2f692f43225d2c2269783a2f2f692f432f78222c5b22636c6f636b225d5d5d/5b5d";

    fn scope(declaration: &str) -> DeclarationScope {
        DeclarationScope::Source {
            authority: "a".to_owned(),
            identity: "i".to_owned(),
            declaration: declaration.to_owned(),
        }
    }

    fn vector() -> PlaceIdentity {
        PlaceIdentity {
            population: scope("ix://i/calls"),
            owner: "c/d".to_owned(),
            template: PlaceTemplate {
                scope: scope("ix://i/C"),
                path: vec![PathEntry::Field {
                    declaring: scope("ix://i/C"),
                    member: "ix://i/C/x".to_owned(),
                    carrier: Carrier {
                        layers: Vec::new(),
                        leaf: CarrierLeaf::Clock,
                    },
                }],
            },
            indices: Vec::new(),
        }
    }

    /// Typed selectors retain exact integers and the identity writer's budget.
    #[trace("TC-3084", "FR-230-AC-43", "FR-230-AC-45", "FR-062-AC-6")]
    #[test]
    fn typed_integer_selectors_preserve_unbounded_values_and_identity_byte_limits() {
        assert_eq!(Decimal::try_from(&Integer::zero()).unwrap().as_str(), "0");
        let huge = Integer::one().shifted_left(128);
        let decimal = Decimal::try_from(&huge).expect("an unbounded nonnegative selector");
        assert_eq!(decimal.as_str(), "340282366920938463463374607431768211456");
        assert!(matches!(
            Decimal::try_from(&huge.neg()),
            Err(IdentityError::Malformed)
        ));
        let mut identity = vector();
        let shape = CollectionShape {
            kind: CollectionKind::Sequence,
            minimum: 0.into(),
            maximum: None,
        };
        let PathEntry::Field { carrier, .. } = &mut identity.template.path[0] else {
            panic!("field vector");
        };
        carrier.layers.push(CarrierLayer::Collection(shape.clone()));
        identity.template.path.push(PathEntry::Collection {
            shape,
            carrier: Carrier {
                layers: Vec::new(),
                leaf: CarrierLeaf::Clock,
            },
        });
        identity.indices.push(SlotIndex {
            path_position: 1.into(),
            index: decimal,
        });
        let text = identity
            .encode(Limits::new(4096))
            .expect("complete identity");
        let bytes = u64::try_from(text.len()).expect("small test identity");
        assert_eq!(
            identity
                .encode(Limits::new(bytes))
                .expect("exact byte ceiling"),
            text
        );
        assert_eq!(
            PlaceIdentity::decode(&text, Limits::new(bytes)).expect("exact selector readback"),
            identity
        );
        let Err(IdentityError::Canonical(filament_canonical::Error::Limit(limit))) =
            identity.encode(Limits::new(bytes - 1))
        else {
            panic!("one byte short must retain the canonical limit refusal");
        };
        assert_eq!(limit.kind, filament_canonical::LimitKind::CanonicalBytes);
        assert_eq!(limit.bound, bytes - 1);
        assert_eq!(limit.required, bytes);
    }

    /// The literal is the independently specified FR-230 vector, not a
    /// comparison between two invocations of this encoder.
    #[trace("TC-3084", "FR-230-AC-43")]
    #[test]
    fn delimiter_vector_has_the_exact_contract_text() {
        let limits = Limits::new(4096);
        assert_eq!(vector().encode(limits).expect("contract vector"), VECTOR);
        assert_eq!(
            PlaceIdentity::decode(VECTOR, limits).expect("canonical vector"),
            vector()
        );
    }

    #[trace("TC-464", "FR-230-AC-45")]
    #[test]
    fn noncanonical_texts_and_old_version_are_refused() {
        let limits = Limits::new(4096);
        for bad in [
            VECTOR.replacen("5b", "5B", 1),
            VECTOR.replacen("/5b5d", "/5b5b22736c6f74222c223031222c2230225d5d", 1),
            VECTOR.replacen("22632f6422", "2022632f6422", 1),
            format!("{VECTOR}/5b5d"),
            VECTOR.replacen("place/v2", "place/v1", 1),
            // The fixed terminal Clock role is part of the contract grammar,
            // even when another carrier leaf is individually well formed.
            VECTOR.replacen("22636c6f636b22", "227265636f726422", 1),
        ] {
            assert!(
                matches!(
                    PlaceIdentity::decode(&bad, limits),
                    Err(IdentityError::Malformed)
                ),
                "{bad}"
            );
        }
    }

    #[trace("TC-3084", "FR-1040-AC-9", "FR-230-AC-49")]
    #[test]
    fn population_and_tagged_nested_slots_remain_distinct() {
        let limits = Limits::new(8192);
        let mut first = vector();
        let shape = CollectionShape {
            kind: CollectionKind::Sequence,
            minimum: 0.into(),
            maximum: Some(2.into()),
        };
        let PathEntry::Field { carrier, .. } = &mut first.template.path[0] else {
            panic!("field vector");
        };
        carrier.layers = vec![CarrierLayer::Collection(shape.clone())];
        carrier.leaf = CarrierLeaf::Tuple;
        first.template.path.extend([
            PathEntry::Collection {
                shape: shape.clone(),
                carrier: Carrier {
                    layers: Vec::new(),
                    leaf: CarrierLeaf::Tuple,
                },
            },
            PathEntry::Tuple {
                position: 0.into(),
                carrier: Carrier {
                    layers: vec![CarrierLayer::Collection(shape.clone())],
                    leaf: CarrierLeaf::Clock,
                },
            },
            PathEntry::Collection {
                shape,
                carrier: Carrier {
                    layers: Vec::new(),
                    leaf: CarrierLeaf::Clock,
                },
            },
        ]);
        first.indices = vec![
            SlotIndex {
                path_position: 1.into(),
                index: 0.into(),
            },
            SlotIndex {
                path_position: 3.into(),
                index: 0.into(),
            },
        ];
        let first_text = first.encode(limits).expect("two tagged slots");
        let mut second = first.clone();
        second.indices[1].index = 1.into();
        let second_text = second.encode(limits).expect("inner slot one");
        assert_ne!(first_text, second_text);
        assert_eq!(
            PlaceIdentity::decode(&first_text, limits).expect("slot zero"),
            first
        );
        assert_eq!(
            PlaceIdentity::decode(&second_text, limits).expect("slot one"),
            second
        );
        assert_eq!(first.indices[0], second.indices[0]);
        assert_eq!(first.template, second.template);
        let mut other_population = first.clone();
        other_population.population = scope("ix://i/archive");
        assert_ne!(
            other_population.encode(limits).expect("archive"),
            first_text
        );
        second.indices.reverse();
        assert!(matches!(
            second.encode(limits),
            Err(IdentityError::Malformed)
        ));
    }

    #[trace("TC-464", "FR-230-AC-45")]
    #[test]
    fn optional_kind_changes_the_identity_and_limits_remain_typed() {
        let limits = Limits::new(4096);
        let mut optional = vector();
        let PathEntry::Field { carrier, .. } = &mut optional.template.path[0] else {
            panic!("field vector");
        };
        carrier.layers.push(CarrierLayer::Option);
        optional.template.path.push(PathEntry::Option);
        let encoded = optional.encode(limits).expect("optional clock");
        assert_ne!(encoded, VECTOR);
        assert_eq!(
            PlaceIdentity::decode(&encoded, limits).expect("optional vector"),
            optional
        );
        assert!(matches!(
            vector().encode(Limits::new(1)),
            Err(IdentityError::Canonical(filament_canonical::Error::Limit(
                _
            )))
        ));
    }
}
