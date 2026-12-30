// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-269: a deciding element's typed value encoding, one tagged form per
//! kernel value kind, and the value types an `Option` or collection carries.
//!
//! Each form holds the kind's own payload exactly: integers as canonical
//! decimal strings, a rational in lowest terms, a decimal as coefficient and
//! scale, a float as its bit pattern in decimal, text as its admitted
//! payload, and native String as its exact Unicode scalar sequence. Every
//! number that can exceed 2^53 is a decimal string, since the
//! one encoder, `filament-canonical`'s, refuses a larger JSON number. The reader
//! mints no declaration identity (ADR-013 O-04, O-05): a record or tuple
//! declaration, a declared unit, each term of a compound unit and an object
//! type each resolve by lookup among the identities the checked package
//! admitted, and a name the package does not hold refuses.
//!
//! One encoder and one reader serve a value of any depth. A form that holds
//! another value or type is written from an explicit heap stack through
//! `filament-canonical`'s event [`filament_canonical::Writer`], each form with a fixed shape through
//! its [`filament_canonical::FixedShape`] serde encoding. The document is read by
//! `filament_canonical::read` into an arena and decoded on an explicit heap
//! stack, its fixed-shape forms through their serde derives.

use alloc::{
    borrow::ToOwned,
    boxed::Box,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::cell::Cell;

use filament_canonical::{Encode, FixedShape, Limits, Node, NodeRef, Sink, Writer};
use filament_exact::{
    admit_text, form, from_admitted_slots_vec, CardinalityBound, CollectionKind, CollectionType,
    Decimal, DecimalType, EffectiveId, EnumMember, EnumShape, FieldValue, FloatType, IeeeValue,
    IeeeWidth, Integer, IntegerInterval, ObjectId, ObjectReference, OptionValue, Outcome, Presence,
    Quantity, Rational, RationalDomain, RoundingMode, Stop, StorageLease, TextPayload, TextProfile,
    TextType, Timestamp, UnitDomain, UnitId, Uuid, Value, ValueType,
};
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use filament_semantic_value::quantity::QuantityUnit;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

use crate::identity_text::{UnitSpelling, WireLimits};
use filament_semantic_value::declaration::{EnvironmentError, EnvironmentFailure};

/// Original structural/value codec failures shared below package and replay.
#[derive(Debug, thiserror::Error)]
pub enum ValueWireError {
    /// Malformed transport JSON, retaining the original decoder error.
    #[error("malformed wire JSON: {0}")]
    Malformed(#[from] serde_json::Error),
    /// The original canonical-reader refusal.
    #[error("unreadable canonical JSON: {0}")]
    Read(#[from] filament_canonical::ReadError),
    /// The original canonical-writer refusal.
    #[error("canonical encoding failed: {0}")]
    Canonical(#[from] filament_canonical::Error),
    /// An invalid structural identity spelling.
    #[error("invalid structural identity in {0}")]
    Digest(&'static str),
    /// A noncanonical integer spelling.
    #[error("noncanonical integer in {0}")]
    Integer(&'static str),
    /// An absent identity member.
    #[error("empty identity in {0}")]
    Empty(&'static str),
    /// A malformed typed payload.
    #[error("malformed typed wire value: {0}")]
    Shape(&'static str),
    /// A native value kind with no declared transport form.
    #[error("the value kind has no wire encoding")]
    UnsupportedElement,
    /// A declaration absent from the actual admitted environment.
    #[error("unresolved declaration in {0}")]
    Unresolved(&'static str),
    /// A value refused by its native constructor.
    #[error("invalid value in {0}")]
    Value(&'static str),
    /// A checked path projection size overflow.
    #[error("wire path size overflow")]
    PathAdmissionSizeOverflow,
    /// A kernel bound, the cancel or an allocation stopped the codec. A stop
    /// is never a verdict on the value.
    #[error("wire codec stopped: {0:?}")]
    Stopped(Stop),
    /// The original declaration-membership storage failure.
    #[error("membership storage failure for {member}: {failure:?}")]
    Storage {
        /// The member whose admission required storage.
        member: &'static str,
        /// The original native storage failure.
        failure: EnvironmentFailure,
    },
}

fn malformed(message: &'static str) -> ValueWireError {
    ValueWireError::Shape(message)
}
pub(crate) fn present<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::Deserialize<'de>,
{
    T::deserialize(decoder).map(Some)
}
pub(crate) fn spelled<T>(
    read: Result<Option<T>, Stop>,
    member: &'static str,
) -> Result<T, ValueWireError> {
    read?.ok_or(ValueWireError::Digest(member))
}

impl From<Stop> for ValueWireError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A kernel refusal of a constructor's operands is `member` being invalid; any
/// other stop is a stop.
fn refined<T>(result: Result<T, Stop>, member: &'static str) -> Result<T, ValueWireError> {
    match result {
        Ok(value) => Ok(value),
        Err(Stop::Semantic(_)) => Err(ValueWireError::Value(member)),
        Err(stop) => Err(ValueWireError::Stopped(stop)),
    }
}

/// A kernel refusal of a constructor's operands is `member` being invalid; any
/// other stop is a stop.
fn stopped_member(stop: Stop, member: &'static str) -> ValueWireError {
    match stop {
        Stop::Semantic(_) => ValueWireError::Value(member),
        stop => ValueWireError::Stopped(stop),
    }
}

/// A completed outcome's value, with the same refusal-or-stop split.
fn completed<T>(outcome: Outcome<T>, member: &'static str) -> Result<T, ValueWireError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => refined(Err(stop), member),
    }
}
/// Whether `value` is a member of `value_type`, with a storage failure of the
/// membership query reported as the undecided `member`, not as "no".
fn admitted(
    types: &TypeEnvironment,
    value_type: &ValueType,
    value: &Value,
    member: &'static str,
    w: &WireLimits<'_>,
) -> Result<bool, ValueWireError> {
    types
        .admits(value_type, value, w.bounds, w.storage)
        .map_err(|error| match error {
            EnvironmentError::Failure(failure) => ValueWireError::Storage { member, failure },
            EnvironmentError::Stopped(stop) => ValueWireError::Stopped(stop),
        })
}

/// Whether every answer is `true`, stopping at the first `false` or failure.
fn all_fit(
    answers: impl Iterator<Item = Result<bool, ValueWireError>>,
    mut poll: impl FnMut() -> Result<(), ValueWireError>,
) -> Result<bool, ValueWireError> {
    for answer in answers {
        poll()?;
        if !answer? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The checked package's admitted declaration identities, which the reader
/// resolves wire digests against.
#[derive(Clone, Copy)]
pub struct ValueWireContext<'a> {
    types: &'a TypeEnvironment,
    limits: WireLimits<'a>,
}

impl<'a> ValueWireContext<'a> {
    /// Borrow the actual admitted type environment used by the enclosing reader,
    /// with the bounds and storage owner the reader constructs values under.
    pub fn new(types: &'a TypeEnvironment, limits: WireLimits<'a>) -> Self {
        Self { types, limits }
    }

    /// The bounds and storage owner this reader constructs under.
    pub fn limits(&self) -> WireLimits<'a> {
        self.limits
    }

    /// The admitted record or tuple declaration whose key is `text`.
    fn composite(
        &self,
        text: &str,
        member: &'static str,
    ) -> Result<&'a CompositeDeclaration, ValueWireError> {
        let key = spelled(
            crate::identity_text::node_from_text(text, &self.limits),
            member,
        )?;
        for declaration in self.types().composites() {
            self.limits.bounds.poll()?;
            if declaration.key() == key {
                return Ok(declaration);
            }
        }
        Err(ValueWireError::Unresolved(member))
    }

    fn types(&self) -> &'a TypeEnvironment {
        self.types
    }

    /// `slots` as a value of `declaration`, refusing slots of another shape
    /// (FSpec FR-351-AC-5): a record's slots are its fields in order, each
    /// present and admitted by the field's type, or absent or null only for
    /// an optional field; a tuple's are its positions, each present and
    /// admitted.
    fn shaped(
        &self,
        declaration: &CompositeDeclaration,
        slots: Vec<FieldValue>,
        staging: StorageLease,
    ) -> Result<Value, ValueWireError> {
        let types = self.types();
        let fits = match declaration.shape() {
            CompositeShape::Record(fields) => {
                fields.len() == slots.len()
                    && all_fit(
                        fields
                            .iter()
                            .zip(slots.iter())
                            .map(|(field, slot)| match slot {
                                FieldValue::Present(value) => admitted(
                                    types,
                                    field.value_type(),
                                    value,
                                    "slots",
                                    &self.limits,
                                ),
                                FieldValue::Absent | FieldValue::Null => {
                                    Ok(field.presence() == Presence::Optional)
                                }
                            }),
                        || self.limits.bounds.poll().map_err(ValueWireError::from),
                    )?
            }
            CompositeShape::Tuple(positions) => {
                positions.len() == slots.len()
                    && all_fit(
                        positions
                            .iter()
                            .zip(slots.iter())
                            .map(|(position, slot)| match slot {
                                FieldValue::Present(value) => {
                                    admitted(types, position, value, "slots", &self.limits)
                                }
                                FieldValue::Absent | FieldValue::Null => Ok(false),
                            }),
                        || self.limits.bounds.poll().map_err(ValueWireError::from),
                    )?
            }
            // A union value is no slot list: its payload is a member, not a
            // record or tuple (QSL-503 adds the union wire form).
            CompositeShape::Union(_) => false,
        };
        if !fits {
            return Err(ValueWireError::Value("slots"));
        }
        drop(staging);
        completed(
            from_admitted_slots_vec(
                declaration.key(),
                slots,
                self.limits.bounds,
                self.limits.storage,
            ),
            "slots",
        )
    }

    /// The admitted object type whose effective identity is `text`.
    pub fn object_type(
        &self,
        text: &str,
        member: &'static str,
    ) -> Result<EffectiveId, ValueWireError> {
        let id = spelled(
            crate::identity_text::effective_from_text(text, &self.limits),
            member,
        )?;
        for declaration in self.types.object_types() {
            self.limits.bounds.poll()?;
            if declaration.key() == id {
                return Ok(declaration.key());
            }
        }
        Err(ValueWireError::Unresolved(member))
    }

    /// A declared unit resolves among the package's units, and every term of
    /// a compound unit among the package's canonical root units.
    fn unit(&self, unit: &UnitWire) -> Result<UnitId, ValueWireError> {
        let parsed = spelled(
            crate::identity_text::unit_from_text(&unit.identity, &self.limits),
            "unit",
        )?;
        match (unit.domain, parsed) {
            (UnitDomainWire::Compound, UnitSpelling::Compound(id)) => {
                for (node, _) in id.compound_terms().into_iter().flatten() {
                    self.limits.bounds.poll()?;
                    let root = matches!(
                        self.types.units().get(UnitId::Declared(node.clone())),
                        Some(QuantityUnit::Declared(unit)) if unit.root() == *node
                    );
                    if !root {
                        return Err(ValueWireError::Unresolved("unit"));
                    }
                }
                Ok(id)
            }
            (UnitDomainWire::Declared, UnitSpelling::Declared(key)) => {
                for id in self.types.units().ids() {
                    self.limits.bounds.poll()?;
                    if id.declared_key() == Some(&key) {
                        return Ok(id);
                    }
                }
                Err(ValueWireError::Unresolved("unit"))
            }
            _ => Err(ValueWireError::Digest("unit")),
        }
    }
}

/// An object reference: universe, object type and object identity.
/// Preserve a native object reference in its shared typed wire form.
pub fn reference_of(
    keys: ValueWireContext<'_>,
    universe: &str,
    object_type: &str,
    object_identity: String,
) -> Result<ObjectReference, ValueWireError> {
    let limits = keys.limits();
    let universe = spelled(
        crate::identity_text::universe_from_text(universe, &limits),
        "universe",
    )?;
    let object =
        ObjectId::construct(object_identity, limits.bounds, limits.storage).map_err(|stop| {
            match stop {
                Stop::Semantic(_) => ValueWireError::Empty("object_identity"),
                other => ValueWireError::Stopped(other),
            }
        })?;
    refined(
        ObjectReference::construct(
            universe,
            keys.object_type(object_type, "type")?,
            object,
            limits.bounds,
            limits.storage,
        ),
        "reference",
    )
}

/// A canonical decimal integer.
fn integer(
    text: &str,
    member: &'static str,
    w: &WireLimits<'_>,
) -> Result<Integer, ValueWireError> {
    w.parse_integer(text)?
        .ok_or(ValueWireError::Integer(member))
}

/// A canonical decimal `u64`.
fn unsigned(text: &str, member: &'static str) -> Result<u64, ValueWireError> {
    let value = text
        .parse::<u64>()
        .map_err(|_| ValueWireError::Integer(member))?;
    if value.to_string() == text {
        Ok(value)
    } else {
        Err(ValueWireError::Integer(member))
    }
}

/// A rational in lowest terms with a positive denominator.
#[derive(Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
struct RationalWire {
    numerator: String,
    denominator: String,
}

impl RationalWire {
    fn of(rational: &Rational, w: &WireLimits<'_>) -> Result<Self, ValueWireError> {
        Ok(Self {
            numerator: w.integer_text(rational.numerator())?,
            denominator: w.integer_text(rational.denominator())?,
        })
    }

    fn read(self, w: &WireLimits<'_>) -> Result<Rational, ValueWireError> {
        let rational = refined(
            Rational::from_parts(
                &integer(&self.numerator, "numerator", w)?,
                &integer(&self.denominator, "denominator", w)?,
                w.bounds,
                w.storage,
            ),
            "rational",
        )?;
        // A rational the constructor reduced or re-signed was not written in
        // its canonical form.
        if w.integer_text(rational.numerator())? != self.numerator
            || w.integer_text(rational.denominator())? != self.denominator
        {
            return Err(ValueWireError::Value("rational"));
        }
        Ok(rational)
    }
}

#[derive(Clone, Copy, Serialize, Deserialize, FixedShape)]
#[serde(rename_all = "kebab-case")]
enum UnitDomainWire {
    Declared,
    Compound,
}

#[derive(Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
struct UnitWire {
    domain: UnitDomainWire,
    identity: String,
}

impl UnitWire {
    fn of(unit: &UnitId, w: &WireLimits<'_>) -> Result<Self, ValueWireError> {
        Ok(Self {
            domain: match unit.domain() {
                UnitDomain::Declared => UnitDomainWire::Declared,
                UnitDomain::Compound => UnitDomainWire::Compound,
            },
            identity: crate::identity_text::unit_text(unit, w)?.unwrap_or_default(),
        })
    }
}

#[derive(Clone, Copy, Serialize, Deserialize, FixedShape)]
#[serde(rename_all = "kebab-case")]
enum WidthWire {
    Binary32,
    Binary64,
}

impl WidthWire {
    fn of(width: IeeeWidth) -> Self {
        match width {
            IeeeWidth::Binary32 => Self::Binary32,
            IeeeWidth::Binary64 => Self::Binary64,
        }
    }

    fn read(self) -> IeeeWidth {
        match self {
            Self::Binary32 => IeeeWidth::Binary32,
            Self::Binary64 => IeeeWidth::Binary64,
        }
    }
}

#[derive(Clone, Copy, Serialize, Deserialize, FixedShape)]
#[serde(rename_all = "kebab-case")]
enum KindWire {
    Sequence,
    Set,
    Bag,
    OrderedSet,
}

impl KindWire {
    fn of(kind: CollectionKind) -> Self {
        match kind {
            CollectionKind::Sequence => Self::Sequence,
            CollectionKind::Set => Self::Set,
            CollectionKind::Bag => Self::Bag,
            CollectionKind::OrderedSet => Self::OrderedSet,
        }
    }

    fn read(self) -> CollectionKind {
        match self {
            Self::Sequence => CollectionKind::Sequence,
            Self::Set => CollectionKind::Set,
            Self::Bag => CollectionKind::Bag,
            Self::OrderedSet => CollectionKind::OrderedSet,
        }
    }
}

/// An inclusive integer interval.
#[derive(Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
struct IntervalWire {
    lower: String,
    upper: String,
}

impl IntervalWire {
    fn of(interval: &IntegerInterval, w: &WireLimits<'_>) -> Result<Self, ValueWireError> {
        Ok(Self {
            lower: w.integer_text(interval.lower())?,
            upper: w.integer_text(interval.upper())?,
        })
    }

    fn read(self, w: &WireLimits<'_>) -> Result<IntegerInterval, ValueWireError> {
        refined(
            IntegerInterval::construct(
                integer(&self.lower, "lower", w)?,
                integer(&self.upper, "upper", w)?,
                w.bounds,
                w.storage,
            ),
            "interval",
        )
    }
}

/// A collection's cardinality bound, each end a decimal string.
#[derive(Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
struct BoundWire {
    minimum: String,
    maximum: String,
}

impl BoundWire {
    fn of(bound: &CardinalityBound) -> Self {
        Self {
            minimum: bound.minimum().to_string(),
            maximum: bound.maximum().to_string(),
        }
    }

    fn read(self) -> Result<CardinalityBound, ValueWireError> {
        CardinalityBound::new(
            unsigned(&self.minimum, "minimum")?,
            unsigned(&self.maximum, "maximum")?,
        )
        .map_err(|_| ValueWireError::Value("bound"))
    }
}

#[derive(Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
struct TextTypeWire {
    min: String,
    max: String,
    profile: String,
}

impl TextTypeWire {
    fn of(text_type: &TextType) -> Self {
        Self {
            min: text_type.min().to_string(),
            max: text_type.max().to_string(),
            profile: text_type.profile().as_str().to_owned(),
        }
    }

    fn read(self) -> Result<TextType, ValueWireError> {
        let profile =
            TextProfile::from_code(&self.profile).ok_or(ValueWireError::Value("profile"))?;
        TextType::new(
            unsigned(&self.min, "min")?,
            unsigned(&self.max, "max")?,
            profile,
        )
        .map_err(|_| ValueWireError::Value("text type"))
    }
}

fn rounding(text: &str) -> Result<RoundingMode, ValueWireError> {
    RoundingMode::from_code(text).ok_or(ValueWireError::Value("rounding"))
}

/// A value type that holds no other type, by its kind. The forms that hold
/// one, `option` and `collection`, are written and read by
/// [`ElementEncode`] and [`Decoder`].
#[derive(Serialize, Deserialize, FixedShape)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum TypeLeafWire {
    Boolean,
    Integer,
    Int {
        interval: IntervalWire,
    },
    Rational {
        numerator: IntervalWire,
        denominator: IntervalWire,
    },
    Decimal {
        lower: String,
        upper: String,
        min_scale: String,
        max_scale: String,
        rounding: String,
    },
    Float {
        width: WidthWire,
        rounding: String,
    },
    Quantity {
        unit: UnitWire,
    },
    Text {
        #[serde(rename = "type")]
        text_type: TextTypeWire,
    },
    String,
    Uuid,
    Timestamp,
    Enum {
        ordered: bool,
        variants: Vec<String>,
    },
    Composite {
        declaration: String,
    },
    Reference {
        object_type: String,
    },
    Population {
        #[serde(
            default,
            deserialize_with = "present",
            skip_serializing_if = "Option::is_none"
        )]
        maximum: Option<String>,
    },
}

impl TypeLeafWire {
    /// Check all leaf payloads that do not need a checked package.
    fn validate_shape(self, w: &WireLimits<'_>) -> Result<(), ValueWireError> {
        match self {
            Self::Boolean | Self::Integer => {}
            Self::Int { interval } => {
                interval.read(w)?;
            }
            Self::Rational {
                numerator,
                denominator,
            } => {
                refined(
                    RationalDomain::construct(
                        numerator.read(w)?,
                        denominator.read(w)?,
                        w.bounds,
                        w.storage,
                    ),
                    "rational domain",
                )?;
            }
            Self::Decimal {
                lower,
                upper,
                min_scale,
                max_scale,
                rounding: mode,
            } => {
                refined(
                    DecimalType::from_bounds(
                        integer(&lower, "lower", w)?,
                        integer(&upper, "upper", w)?,
                        unsigned(&min_scale, "min_scale")?,
                        unsigned(&max_scale, "max_scale")?,
                        rounding(&mode)?,
                        w.bounds,
                        w.storage,
                    ),
                    "decimal type",
                )?
                .map_err(|_| ValueWireError::Value("decimal type"))?;
            }
            Self::Float { rounding: mode, .. } => {
                rounding(&mode)?;
            }
            Self::Quantity { unit } => {
                spelled(
                    crate::identity_text::unit_from_text(&unit.identity, w),
                    "unit",
                )?;
            }
            Self::Text { text_type } => {
                text_type.read()?;
            }
            Self::String => {}
            Self::Uuid | Self::Timestamp => {}
            Self::Enum { ordered, variants } => {
                let variants = variants
                    .iter()
                    .map(|variant| {
                        spelled(
                            crate::identity_text::variant_from_text(variant, w),
                            "variant",
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let expected = variants.len();
                let shape = refined(
                    EnumShape::construct(ordered, variants, w.bounds, w.storage),
                    "variants",
                )?;
                if shape.variants().count() != expected {
                    return Err(ValueWireError::Value("variants"));
                }
            }
            Self::Composite { declaration } => {
                spelled(
                    crate::identity_text::node_from_text(&declaration, w),
                    "declaration",
                )?;
            }
            Self::Reference { object_type } => {
                spelled(
                    crate::identity_text::effective_from_text(&object_type, w),
                    "type",
                )?;
            }
            Self::Population { maximum } => {
                if let Some(maximum) = maximum {
                    unsigned(&maximum, "maximum")?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn of(
        value_type: &ValueType,
        w: &WireLimits<'_>,
    ) -> Result<Option<Self>, ValueWireError> {
        Ok(Some(match value_type {
            ValueType::Boolean => Self::Boolean,
            ValueType::Integer => Self::Integer,
            ValueType::Int(interval) => Self::Int {
                interval: IntervalWire::of(interval, w)?,
            },
            ValueType::Rational(domain) => Self::Rational {
                numerator: IntervalWire::of(domain.numerator(), w)?,
                denominator: IntervalWire::of(domain.denominator(), w)?,
            },
            ValueType::Decimal(decimal) => Self::Decimal {
                lower: w.integer_text(decimal.lower())?,
                upper: w.integer_text(decimal.upper())?,
                min_scale: decimal.min_scale().to_string(),
                max_scale: decimal.max_scale().to_string(),
                rounding: decimal.rounding().as_str().to_owned(),
            },
            ValueType::Float(float) => Self::Float {
                width: WidthWire::of(float.width()),
                rounding: float.rounding().as_str().to_owned(),
            },
            ValueType::Quantity(unit) => Self::Quantity {
                unit: UnitWire::of(unit, w)?,
            },
            ValueType::Text(text_type) => Self::Text {
                text_type: TextTypeWire::of(text_type),
            },
            ValueType::String => Self::String,
            ValueType::Uuid => Self::Uuid,
            ValueType::Timestamp => Self::Timestamp,
            ValueType::Enum(shape) => Self::Enum {
                ordered: shape.is_ordered(),
                variants: shape
                    .variants()
                    .map(|variant| {
                        crate::identity_text::variant_text(variant, w)
                            .map(Option::unwrap_or_default)
                    })
                    .collect::<Result<_, _>>()?,
            },
            ValueType::Composite(declaration) => Self::Composite {
                declaration: crate::identity_text::node_text(declaration, w)?,
            },
            ValueType::Reference(object_type) => Self::Reference {
                object_type: crate::identity_text::effective_text(object_type).unwrap_or_default(),
            },
            ValueType::Population(maximum) => Self::Population {
                maximum: maximum.map(|maximum| maximum.to_string()),
            },
            ValueType::ClockReference => return Ok(None),
            ValueType::Option(_)
            | ValueType::Collection(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Map(_)
            | ValueType::Bytes
            | ValueType::JsonObject => return Ok(None),
        }))
    }

    fn read(self, keys: ValueWireContext<'_>) -> Result<ValueType, ValueWireError> {
        let limits = keys.limits();
        let w = &limits;
        Ok(match self {
            Self::Boolean => ValueType::Boolean,
            Self::Integer => ValueType::Integer,
            Self::Int { interval } => ValueType::Int(interval.read(w)?),
            Self::Rational {
                numerator,
                denominator,
            } => ValueType::Rational(refined(
                RationalDomain::construct(
                    numerator.read(w)?,
                    denominator.read(w)?,
                    w.bounds,
                    w.storage,
                ),
                "rational domain",
            )?),
            Self::Decimal {
                lower,
                upper,
                min_scale,
                max_scale,
                rounding: mode,
            } => ValueType::Decimal(
                refined(
                    DecimalType::from_bounds(
                        integer(&lower, "lower", w)?,
                        integer(&upper, "upper", w)?,
                        unsigned(&min_scale, "min_scale")?,
                        unsigned(&max_scale, "max_scale")?,
                        rounding(&mode)?,
                        w.bounds,
                        w.storage,
                    ),
                    "decimal type",
                )?
                .map_err(|_| ValueWireError::Value("decimal type"))?,
            ),
            Self::Float {
                width,
                rounding: mode,
            } => ValueType::Float(FloatType::new(width.read(), rounding(&mode)?)),
            Self::Quantity { unit } => ValueType::Quantity(keys.unit(&unit)?),
            Self::Text { text_type } => ValueType::Text(text_type.read()?),
            Self::String => ValueType::String,
            Self::Uuid => ValueType::Uuid,
            Self::Timestamp => ValueType::Timestamp,
            Self::Enum { ordered, variants } => {
                let variants = variants
                    .iter()
                    .map(|variant| {
                        spelled(
                            crate::identity_text::variant_from_text(variant, w),
                            "variant",
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let expected = variants.len();
                let shape = refined(
                    EnumShape::construct(ordered, variants, w.bounds, w.storage),
                    "variants",
                )?;
                // A repeated variant collapses in the shape: it was not one
                // variant set.
                if shape.variants().count() != expected {
                    return Err(ValueWireError::Value("variants"));
                }
                ValueType::Enum(shape)
            }
            Self::Composite { declaration } => {
                ValueType::Composite(keys.composite(&declaration, "declaration")?.key())
            }
            Self::Reference { object_type } => {
                ValueType::Reference(keys.object_type(&object_type, "object_type")?)
            }
            Self::Population { maximum } => ValueType::Population(
                maximum
                    .map(|maximum| unsigned(&maximum, "maximum"))
                    .transpose()?,
            ),
        })
    }
}

/// A value that holds no other value or type, by its kind. The forms that
/// hold one, `option`, `composite` and `collection`, are written and read by
/// [`ElementEncode`] and [`Decoder`].
#[derive(Serialize, Deserialize, FixedShape)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum ScalarWire {
    Boolean {
        value: bool,
    },
    Integer {
        decimal: String,
    },
    Rational {
        value: RationalWire,
    },
    Decimal {
        coefficient: String,
        scale: u32,
    },
    Float {
        width: WidthWire,
        bits: String,
    },
    Quantity {
        magnitude: RationalWire,
        unit: UnitWire,
    },
    Text {
        #[serde(rename = "type")]
        text_type: TextTypeWire,
        payload: String,
    },
    String {
        text: String,
    },
    Uuid {
        text: String,
    },
    Timestamp {
        nanoseconds: String,
    },
    Enum {
        variant: String,
        rank: u32,
    },
    Reference {
        universe: String,
        #[serde(rename = "type")]
        object_type: String,
        object_identity: String,
    },
}

/// The text `payload` admitted into `text_type` under the reader's bounds.
fn admitted_text(
    payload: &str,
    text_type: TextType,
    w: &WireLimits<'_>,
) -> Result<filament_exact::Text, ValueWireError> {
    let payload = refined(
        TextPayload::construct(payload, None, w.bounds, w.storage),
        "payload",
    )?;
    completed(
        admit_text(&payload, &text_type, w.bounds, w.storage),
        "payload",
    )
}

impl ScalarWire {
    /// Check every package-independent payload invariant before a public
    /// reader returns a witness whose package may never be supplied.
    fn validate_shape(self, w: &WireLimits<'_>) -> Result<(), ValueWireError> {
        match self {
            Self::Boolean { .. } => {}
            Self::Integer { decimal } => {
                integer(&decimal, "decimal", w)?;
            }
            Self::Rational { value } => {
                value.read(w)?;
            }
            Self::Decimal { coefficient, .. } => {
                integer(&coefficient, "coefficient", w)?;
            }
            Self::Float { width, bits } => {
                let bits = unsigned(&bits, "bits")?;
                if matches!(width, WidthWire::Binary32) {
                    u32::try_from(bits).map_err(|_| ValueWireError::Value("bits"))?;
                }
            }
            Self::Quantity { magnitude, unit } => {
                magnitude.read(w)?;
                spelled(
                    crate::identity_text::unit_from_text(&unit.identity, w),
                    "unit",
                )?;
            }
            Self::Text { text_type, payload } => {
                let text_type = text_type.read()?;
                admitted_text(&payload, text_type, w)?;
            }
            Self::String { .. } => {}
            Self::Uuid { text } => {
                Uuid::from_canonical_text(&text).map_err(|_| ValueWireError::Value("text"))?;
            }
            Self::Timestamp { nanoseconds } => {
                Timestamp::from_canonical_text(&nanoseconds, w.bounds, w.storage)
                    .map_err(|stop| stopped_member(stop, "nanoseconds"))?;
            }
            Self::Enum { variant, .. } => {
                spelled(
                    crate::identity_text::variant_from_text(&variant, w),
                    "variant",
                )?;
            }
            Self::Reference {
                universe,
                object_type,
                object_identity,
            } => {
                spelled(
                    crate::identity_text::universe_from_text(&universe, w),
                    "universe",
                )?;
                spelled(
                    crate::identity_text::effective_from_text(&object_type, w),
                    "type",
                )?;
                ObjectId::construct(object_identity, w.bounds, w.storage).map_err(
                    |stop| match stop {
                        Stop::Semantic(_) => ValueWireError::Empty("object_identity"),
                        other => ValueWireError::Stopped(other),
                    },
                )?;
            }
        }
        Ok(())
    }

    pub(crate) fn of(value: &Value, w: &WireLimits<'_>) -> Result<Option<Self>, ValueWireError> {
        Ok(Some(match value {
            Value::Boolean(value) => Self::Boolean { value: *value },
            Value::Integer(integer) => Self::Integer {
                decimal: w.integer_text(integer)?,
            },
            Value::Rational(rational) => Self::Rational {
                value: RationalWire::of(rational, w)?,
            },
            Value::Decimal(decimal) => Self::Decimal {
                coefficient: w.integer_text(decimal.representation().coefficient())?,
                scale: decimal.representation().scale(),
            },
            Value::Float(float) => Self::Float {
                width: WidthWire::of(float.width()),
                bits: float.bits().to_string(),
            },
            Value::Quantity(quantity) => Self::Quantity {
                magnitude: RationalWire::of(quantity.magnitude(), w)?,
                unit: UnitWire::of(quantity.unit(), w)?,
            },
            Value::Text(text) => Self::Text {
                text_type: TextTypeWire::of(text.text_type()),
                payload: text.payload().as_str().to_owned(),
            },
            Value::String(text) => Self::String {
                text: text.as_str().to_owned(),
            },
            Value::Uuid(uuid) => Self::Uuid {
                text: uuid.to_string(),
            },
            Value::Timestamp(stamp) => Self::Timestamp {
                nanoseconds: stamp.nanoseconds().to_string(),
            },
            Value::Enum(member) => Self::Enum {
                variant: crate::identity_text::variant_text(member.variant(), w)?
                    .unwrap_or_default(),
                rank: member.rank(),
            },
            Value::Reference(reference) => Self::Reference {
                universe: crate::identity_text::universe_text(reference.universe(), w)?,
                object_type: crate::identity_text::effective_text(reference.object_type())
                    .unwrap_or_default(),
                object_identity: reference.object().as_str().to_owned(),
            },
            Value::ClockReference(_) => return Ok(None),
            Value::Option(_)
            | Value::Composite(_)
            | Value::Collection(_)
            | Value::Population(_)
            | Value::Union(_)
            | Value::Map(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::UnavailableSequenceOccurrence => return Ok(None),
        }))
    }

    fn read(self, keys: ValueWireContext<'_>) -> Result<Value, ValueWireError> {
        let limits = keys.limits();
        let w = &limits;
        Ok(match self {
            Self::Boolean { value } => Value::Boolean(value),
            Self::Integer { decimal } => Value::Integer(integer(&decimal, "decimal", w)?),
            Self::Rational { value } => Value::Rational(value.read(w)?),
            Self::Decimal { coefficient, scale } => Value::Decimal(refined(
                Decimal::from_coefficient(
                    integer(&coefficient, "coefficient", w)?,
                    scale,
                    w.bounds,
                    w.storage,
                ),
                "decimal",
            )?),
            Self::Float { width, bits } => {
                let bits = unsigned(&bits, "bits")?;
                Value::Float(match width {
                    WidthWire::Binary32 => IeeeValue::binary32(
                        u32::try_from(bits).map_err(|_| ValueWireError::Value("bits"))?,
                    ),
                    WidthWire::Binary64 => IeeeValue::binary64(bits),
                })
            }
            Self::Quantity { magnitude, unit } => {
                Value::Quantity(Quantity::new(magnitude.read(w)?, keys.unit(&unit)?))
            }
            Self::Text { text_type, payload } => {
                let text_type = text_type.read()?;
                Value::Text(admitted_text(&payload, text_type, w)?)
            }
            Self::String { text } => refined(Value::string(&text, w.bounds, w.storage), "text")?,
            Self::Uuid { text } => Value::Uuid(
                Uuid::from_canonical_text(&text).map_err(|_| ValueWireError::Value("text"))?,
            ),
            Self::Timestamp { nanoseconds } => Value::Timestamp(
                Timestamp::from_canonical_text(&nanoseconds, w.bounds, w.storage)
                    .map_err(|stop| stopped_member(stop, "nanoseconds"))?,
            ),
            Self::Enum { variant, rank } => Value::Enum(refined(
                EnumMember::construct(
                    spelled(
                        crate::identity_text::variant_from_text(&variant, w),
                        "variant",
                    )?,
                    rank,
                    w.bounds,
                    w.storage,
                ),
                "variant",
            )?),
            Self::Reference {
                universe,
                object_type,
                object_identity,
            } => Value::Reference(reference_of(
                keys,
                &universe,
                &object_type,
                object_identity,
            )?),
        })
    }
}

/// A deciding element's FR-269 encoding, as the JSON the cause document
/// holds in its place: written by [`encode_element`], and refused when a
/// `filament-canonical` limit or number bound is reached.
/// Encode a native value using the canonical iterative value writer.
pub fn encode_element(value: &Value, w: &WireLimits<'_>) -> Result<Box<RawValue>, ValueWireError> {
    let encode = ElementEncode {
        root: ElementRoot::Value(value),
        limits: *w,
        unsupported: Cell::new(false),
        stopped: core::cell::RefCell::new(None),
    };
    match filament_canonical::to_vec(&encode, Limits::new(u64::MAX)) {
        Ok(bytes) => {
            let text =
                String::from_utf8(bytes).map_err(|_| ValueWireError::Value("canonical text"))?;
            Ok(RawValue::from_string(text)?)
        }
        Err(error) => Err(encode.failure(error)),
    }
}

/// Write one admitted value into an existing canonical result writer.
pub fn write_element<S: Sink + ?Sized>(
    value: &Value,
    w: &WireLimits<'_>,
    writer: &mut Writer<'_, S>,
) -> Result<(), ValueWireError> {
    let encode = ElementEncode {
        root: ElementRoot::Value(value),
        limits: *w,
        unsupported: Cell::new(false),
        stopped: core::cell::RefCell::new(None),
    };
    encode
        .encode_into(writer)
        .map_err(|error| encode.failure(error))
}

/// Encode one admitted type with the same iterative forms used by values.
pub fn encode_type_element(
    value_type: &ValueType,
    w: &WireLimits<'_>,
) -> Result<Box<RawValue>, ValueWireError> {
    let encode = ElementEncode {
        root: ElementRoot::Type(value_type),
        limits: *w,
        unsupported: Cell::new(false),
        stopped: core::cell::RefCell::new(None),
    };
    match filament_canonical::to_vec(&encode, Limits::new(u64::MAX)) {
        Ok(bytes) => {
            let text =
                String::from_utf8(bytes).map_err(|_| ValueWireError::Value("canonical text"))?;
            Ok(RawValue::from_string(text)?)
        }
        Err(error) => Err(encode.failure(error)),
    }
}

/// Write one admitted value type into an existing canonical result writer.
pub fn write_type_element<S: Sink + ?Sized>(
    value_type: &ValueType,
    w: &WireLimits<'_>,
    writer: &mut Writer<'_, S>,
) -> Result<(), ValueWireError> {
    let encode = ElementEncode {
        root: ElementRoot::Type(value_type),
        limits: *w,
        unsupported: Cell::new(false),
        stopped: core::cell::RefCell::new(None),
    };
    encode
        .encode_into(writer)
        .map_err(|error| encode.failure(error))
}

/// Count a value's canonical wire bytes without allocating the encoded text.
#[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
/// Count canonical value bytes without retaining the output.
pub fn encoded_element_len(value: &Value, w: &WireLimits<'_>) -> Result<usize, ValueWireError> {
    struct Counter(u64);
    impl Sink for Counter {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
            self.0 = self.0.saturating_add(bytes.len() as u64);
            Ok(())
        }
    }

    let encode = ElementEncode {
        root: ElementRoot::Value(value),
        limits: *w,
        unsupported: Cell::new(false),
        stopped: core::cell::RefCell::new(None),
    };
    let mut counter = Counter(0);
    match filament_canonical::encode(&mut counter, &encode, Limits::new(u64::MAX)) {
        Ok(_) => usize::try_from(counter.0).map_err(|_| ValueWireError::Value("canonical size")),
        Err(error) => Err(encode.failure(error)),
    }
}

/// A deciding element as `filament-canonical` encodes it: forms with a fixed
/// shape through their serde encoding, the forms that hold another value or
/// type from an explicit heap stack of pending steps.
struct ElementEncode<'v> {
    root: ElementRoot<'v>,
    limits: WireLimits<'v>,
    /// Set when the value holds a kind with no encoding.
    unsupported: Cell<bool>,
    /// The kernel stop that ended the walk, when one did.
    stopped: core::cell::RefCell<Option<Stop>>,
}

enum ElementRoot<'v> {
    Value(&'v Value),
    Type(&'v ValueType),
}

impl ElementEncode<'_> {
    /// End the walk on a kernel stop, keeping the stop for the caller.
    fn stop(&self, error: ValueWireError) -> filament_canonical::Error {
        if let ValueWireError::Stopped(stop) = error {
            *self.stopped.borrow_mut() = Some(stop);
        }
        filament_canonical::Error::Serialize("the wire codec stopped".to_owned())
    }

    /// The error an encode that failed reports.
    fn failure(&self, error: filament_canonical::Error) -> ValueWireError {
        if self.unsupported.get() {
            return ValueWireError::UnsupportedElement;
        }
        match self.stopped.borrow_mut().take() {
            Some(stop) => ValueWireError::Stopped(stop),
            None => ValueWireError::Canonical(error),
        }
    }
}

/// One step of [`ElementEncode`].
enum Emit<'v> {
    /// Encode a value.
    Value(&'v Value),
    /// Encode a value type.
    Type(&'v ValueType),
    /// Encode a collection type.
    Collection(&'v CollectionType),
    /// Encode a cardinality bound.
    Bound(CardinalityBound),
    /// Encode a composite's slot.
    Slot(&'v FieldValue),
    /// A member name of the open object.
    Name(&'static str),
    /// Open an array.
    BeginArray,
    /// Close the open array.
    EndArray,
    /// Close the open object.
    EndObject,
}

impl ElementEncode<'_> {
    /// Open an object holding `kind`; its remaining members are `next`.
    fn open_kind<'v, S: Sink + ?Sized>(
        writer: &mut Writer<'_, S>,
        kind: &str,
        next: impl IntoIterator<Item = Emit<'v>>,
        pending: &mut Vec<Emit<'v>>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_object()?;
        writer.name("kind")?;
        writer.string(kind)?;
        let steps: Vec<Emit<'v>> = next.into_iter().collect();
        pending.extend(steps.into_iter().rev());
        Ok(())
    }
}

impl filament_canonical::Encode for ElementEncode<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let mut pending = vec![match self.root {
            ElementRoot::Value(value) => Emit::Value(value),
            ElementRoot::Type(value_type) => Emit::Type(value_type),
        }];
        while let Some(step) = pending.pop() {
            match step {
                Emit::Name(name) => writer.name(name)?,
                Emit::BeginArray => writer.begin_array()?,
                Emit::EndArray => writer.end_array()?,
                Emit::EndObject => writer.end_object()?,
                Emit::Bound(bound) => writer.serialize(&BoundWire::of(&bound))?,
                Emit::Slot(FieldValue::Absent) => {
                    writer.begin_object()?;
                    writer.name("slot")?;
                    writer.string("absent")?;
                    writer.end_object()?;
                }
                Emit::Slot(FieldValue::Null) => {
                    writer.begin_object()?;
                    writer.name("slot")?;
                    writer.string("null")?;
                    writer.end_object()?;
                }
                Emit::Slot(FieldValue::Present(value)) => {
                    writer.begin_object()?;
                    writer.name("slot")?;
                    writer.string("present")?;
                    pending.extend([Emit::EndObject, Emit::Value(value), Emit::Name("value")]);
                }
                Emit::Value(value) => match value {
                    Value::Option(option) => {
                        let mut next = vec![
                            Emit::Name("payload_type"),
                            Emit::Type(option.payload_type()),
                        ];
                        if let Some(payload) = option.payload() {
                            next.extend([Emit::Name("payload"), Emit::Value(payload)]);
                        }
                        next.push(Emit::EndObject);
                        Self::open_kind(writer, "option", next, &mut pending)?;
                    }
                    Value::Composite(composite) => {
                        writer.begin_object()?;
                        writer.name("kind")?;
                        writer.string("composite")?;
                        writer.name("declaration")?;
                        writer.string(
                            &crate::identity_text::node_text(composite.declaration(), &self.limits)
                                .map_err(|stop| self.stop(stop.into()))?,
                        )?;
                        writer.name("slots")?;
                        writer.begin_array()?;
                        let mut next: Vec<Emit<'_>> =
                            composite.slots().iter().map(Emit::Slot).collect();
                        next.extend([Emit::EndArray, Emit::EndObject]);
                        pending.extend(next.into_iter().rev());
                    }
                    Value::Collection(collection) => {
                        let mut next = vec![
                            Emit::Name("type"),
                            Emit::Collection(collection.collection_type()),
                            Emit::Name("elements"),
                            Emit::BeginArray,
                        ];
                        next.extend(collection.elements().iter().map(Emit::Value));
                        next.extend([Emit::EndArray, Emit::EndObject]);
                        Self::open_kind(writer, "collection", next, &mut pending)?;
                    }
                    // A state clause cannot name a population (ADR-016 FE-4),
                    // so no claim's domain holds one, and no source form
                    // builds a union.
                    Value::Population(_) | Value::Union(_) => {
                        self.unsupported.set(true);
                        return Err(filament_canonical::Error::Serialize(
                            "this value kind has no deciding-element encoding".to_owned(),
                        ));
                    }
                    scalar => match ScalarWire::of(scalar, &self.limits)
                        .map_err(|error| self.stop(error))?
                    {
                        Some(wire) => writer.serialize(&wire)?,
                        None => {
                            return Err(filament_canonical::Error::Internal {
                                invariant: "a value is a scalar or one of the forms matched above",
                            });
                        }
                    },
                },
                Emit::Type(value_type) => match value_type {
                    ValueType::Map(_)
                    | ValueType::BoundedQuantity(_)
                    | ValueType::CarriedQuantity(_) => {
                        self.unsupported.set(true);
                        return Err(filament_canonical::Error::Serialize(
                            "the selected type has no deciding-element encoding".to_owned(),
                        ));
                    }
                    ValueType::Option(payload) => Self::open_kind(
                        writer,
                        "option",
                        [Emit::Name("payload"), Emit::Type(payload), Emit::EndObject],
                        &mut pending,
                    )?,
                    ValueType::Collection(collection_type) => Self::open_kind(
                        writer,
                        "collection",
                        [
                            Emit::Name("type"),
                            Emit::Collection(collection_type),
                            Emit::EndObject,
                        ],
                        &mut pending,
                    )?,
                    leaf => match TypeLeafWire::of(leaf, &self.limits)
                        .map_err(|error| self.stop(error))?
                    {
                        Some(wire) => writer.serialize(&wire)?,
                        None => {
                            return Err(filament_canonical::Error::Internal {
                                invariant: "a type is a leaf or one of the forms matched above",
                            });
                        }
                    },
                },
                Emit::Collection(collection_type) => {
                    writer.begin_object()?;
                    writer.name("collection")?;
                    writer.serialize(&KindWire::of(collection_type.kind()))?;
                    writer.name("element")?;
                    let mut next = vec![Emit::Type(collection_type.element())];
                    if let Some(bound) = collection_type.bound() {
                        next.extend([Emit::Name("bound"), Emit::Bound(bound)]);
                    }
                    next.push(Emit::EndObject);
                    pending.extend(next.into_iter().rev());
                }
            }
        }
        Ok(())
    }
}

/// Fields of one document object: its members, with every name checked
/// against the form's own.
struct Fields<'d> {
    node: NodeRef<'d>,
}

impl<'d> Fields<'d> {
    /// `node`'s members, refusing a node that is no object and any member
    /// not in `allowed`.
    fn of(
        node: NodeRef<'d>,
        allowed: &[&str],
        bounds: &filament_exact::Bounds,
    ) -> Result<Self, ValueWireError> {
        let Node::Object(members) = node.node() else {
            return Err(malformed("a deciding-element form is not an object"));
        };
        for (name, _) in members {
            bounds.poll()?;
            if !allowed.contains(&name) {
                return Err(malformed("a deciding-element form holds an unknown member"));
            }
        }
        Ok(Self { node })
    }

    fn of_reserved(
        node: NodeRef<'d>,
        allowed: &[&str],
        bounds: &filament_exact::Bounds,
        scratch: &mut StorageLease,
    ) -> Result<Self, ValueWireError> {
        let _ = scratch;
        Self::of(node, allowed, bounds)
    }

    fn get(&self, name: &str) -> Option<NodeRef<'d>> {
        self.node.get(name)
    }

    fn require(&self, name: &str) -> Result<NodeRef<'d>, ValueWireError> {
        self.get(name)
            .ok_or_else(|| malformed("a deciding-element form is missing a member"))
    }
}

/// `node` as a string.
fn string_of<'d>(node: NodeRef<'d>) -> Result<&'d str, ValueWireError> {
    match node.node() {
        Node::String(text) => Ok(text),
        _ => Err(malformed("a deciding-element member is not a string")),
    }
}

/// `node`'s `kind` member, when it has a string one.
fn kind_of<'d>(node: NodeRef<'d>) -> Option<&'d str> {
    match node.get("kind")?.node() {
        Node::String(kind) => Some(kind),
        _ => None,
    }
}

/// A fixed-shape form read from its document node: the node's canonical
/// text through the form's serde derive, whose depth the form fixes.
struct FixedBudget<'a> {
    bounds: &'a filament_exact::Bounds,
    lease: StorageLease,
    stop: Option<Stop>,
}

impl FixedBudget<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        let total = self
            .lease
            .bytes()
            .checked_add(filament_exact::length_amount(bytes))
            .ok_or_else(|| {
                self.stop = Some(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: bytes,
                }));
                filament_canonical::ReservationDenied
            })?;
        self.lease.resize(total).map_err(|stop| {
            self.stop = Some(stop);
            filament_canonical::ReservationDenied
        })
    }
}

impl filament_canonical::Reservation for FixedBudget<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        FixedBudget::reserve(self, bytes)
    }

    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        match request {
            filament_canonical::ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            filament_canonical::ReservationRequest::Work { .. }
            | filament_canonical::ReservationRequest::Initialized { .. } => {
                self.bounds.poll().map_err(|stop| {
                    self.stop = Some(stop);
                    filament_canonical::ReservationDenied
                })
            }
            _ => self.bounds.poll().map_err(|stop| {
                self.stop = Some(stop);
                filament_canonical::ReservationDenied
            }),
        }
    }
}

struct FixedSink<'a, 'b> {
    bytes: Vec<u8>,
    budget: &'a mut FixedBudget<'b>,
}

impl filament_canonical::Sink for FixedSink<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        let needed = self.bytes.len().checked_add(bytes.len()).ok_or(
            filament_canonical::Error::Allocation {
                requested: usize::MAX,
            },
        )?;
        if needed > self.bytes.capacity() {
            let capacity = self
                .bytes
                .capacity()
                .checked_mul(2)
                .unwrap_or(needed)
                .max(needed)
                .max(4);
            self.budget.reserve(capacity).map_err(|_| {
                filament_canonical::Error::ReservationDenied {
                    requested: capacity,
                }
            })?;
            self.bytes
                .try_reserve_exact(capacity.saturating_sub(self.bytes.len()))
                .map_err(|_| filament_canonical::Error::Allocation {
                    requested: capacity,
                })?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

fn canonical_error(error: filament_canonical::Error) -> ValueWireError {
    match error {
        filament_canonical::Error::Allocation { requested }
        | filament_canonical::Error::ReservationDenied { requested } => {
            ValueWireError::Stopped(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: requested,
            }))
        }
        other => ValueWireError::Canonical(other),
    }
}

fn fixed<T: serde::de::DeserializeOwned>(
    node: NodeRef<'_>,
    limits: &WireLimits<'_>,
) -> Result<T, ValueWireError> {
    let mut writer_budget = FixedBudget {
        bounds: limits.bounds,
        lease: limits.storage.reserve(0)?,
        stop: None,
    };
    let mut sink_budget = FixedBudget {
        bounds: limits.bounds,
        lease: limits.storage.reserve(0)?,
        stop: None,
    };
    let mut sink = FixedSink {
        bytes: Vec::new(),
        budget: &mut sink_budget,
    };
    let encoded = filament_canonical::encode_with_reservation(
        &mut sink,
        &node,
        Limits::new(u64::MAX),
        &mut writer_budget,
    );
    if let Err(error) = encoded {
        if let Some(stop) = writer_budget
            .stop
            .take()
            .or_else(|| sink.budget.stop.take())
        {
            return Err(ValueWireError::Stopped(stop));
        }
        return Err(canonical_error(error));
    }
    Ok(serde_json::from_slice(&sink.bytes)?)
}

fn fixed_with<T, R>(
    node: NodeRef<'_>,
    limits: &WireLimits<'_>,
    read: impl FnOnce(T) -> Result<R, ValueWireError>,
) -> Result<R, ValueWireError>
where
    T: serde::de::DeserializeOwned,
{
    fn scratch_bound(
        node: NodeRef<'_>,
        limits: &WireLimits<'_>,
        depth: usize,
    ) -> Result<usize, ValueWireError> {
        limits.bounds.poll()?;
        if depth > 64 {
            return Err(malformed("a fixed leaf is too deeply nested"));
        }
        let mut bytes = 64_usize;
        match node.node() {
            Node::Null | Node::Bool(_) => {}
            Node::Number(number) => {
                bytes = bytes
                    .checked_add(number.text().len().saturating_mul(8))
                    .ok_or(ValueWireError::Value("fixed leaf size"))?;
            }
            Node::String(text) => {
                bytes = bytes
                    .checked_add(text.len().saturating_mul(8))
                    .ok_or(ValueWireError::Value("fixed leaf size"))?;
            }
            Node::Array(items) => {
                for item in items {
                    bytes = bytes
                        .checked_add(scratch_bound(item, limits, depth + 1)?)
                        .ok_or(ValueWireError::Value("fixed leaf size"))?;
                }
            }
            Node::Object(members) => {
                for (name, value) in members {
                    let member_bytes = scratch_bound(value, limits, depth + 1)?;
                    bytes = bytes
                        .checked_add(name.len().saturating_mul(8))
                        .and_then(|total| total.checked_add(member_bytes))
                        .ok_or(ValueWireError::Value("fixed leaf size"))?;
                }
            }
        }
        Ok(bytes)
    }
    let funded = scratch_bound(node, limits, 0)?;
    let _lease = limits
        .storage
        .reserve(filament_exact::length_amount(funded))?;
    read(fixed::<T>(node, limits)?)
}

/// Validate the package-independent typed shape of one deciding element.
/// Declaration resolution remains a consumer's responsibility because a
/// `/2` document does not carry the checked package.
/// Validate the closed typed value form before semantic reconstruction.
pub fn validate_element_shape(node: NodeRef<'_>, w: &WireLimits<'_>) -> Result<(), ValueWireError> {
    enum Check<'a> {
        Value(NodeRef<'a>),
        Type(NodeRef<'a>),
        Collection(NodeRef<'a>),
    }
    let mut work = vec![Check::Value(node)];
    while let Some(check) = work.pop() {
        w.bounds.poll()?;
        match check {
            Check::Value(node) => match kind_of(node) {
                Some("option") => {
                    let fields = Fields::of(node, &["kind", "payload_type", "payload"], w.bounds)?;
                    if let Some(payload) = fields.get("payload") {
                        work.push(Check::Value(payload));
                    }
                    work.push(Check::Type(fields.require("payload_type")?));
                }
                Some("composite") => {
                    let fields = Fields::of(node, &["kind", "declaration", "slots"], w.bounds)?;
                    string_of(fields.require("declaration")?)?;
                    let Node::Array(slots) = fields.require("slots")?.node() else {
                        return Err(malformed("a composite's slots are not an array"));
                    };
                    for slot in slots {
                        w.bounds.poll()?;
                        let slot = Fields::of(slot, &["slot", "value"], w.bounds)?;
                        match (string_of(slot.require("slot")?)?, slot.get("value")) {
                            ("present", Some(value)) => work.push(Check::Value(value)),
                            ("absent" | "null", None) => {}
                            _ => return Err(malformed("a composite slot has the wrong shape")),
                        }
                    }
                }
                Some("collection") => {
                    let fields = Fields::of(node, &["kind", "type", "elements"], w.bounds)?;
                    let Node::Array(elements) = fields.require("elements")?.node() else {
                        return Err(malformed("a collection's elements are not an array"));
                    };
                    for element in elements {
                        w.bounds.poll()?;
                        work.push(Check::Value(element));
                    }
                    work.push(Check::Collection(fields.require("type")?));
                }
                _ => {
                    fixed_with::<ScalarWire, _>(node, w, |wire| wire.validate_shape(w))?;
                }
            },
            Check::Type(node) => match kind_of(node) {
                Some("option") => {
                    let fields = Fields::of(node, &["kind", "payload"], w.bounds)?;
                    work.push(Check::Type(fields.require("payload")?));
                }
                Some("collection") => {
                    let fields = Fields::of(node, &["kind", "type"], w.bounds)?;
                    work.push(Check::Collection(fields.require("type")?));
                }
                _ => {
                    fixed_with::<TypeLeafWire, _>(node, w, |wire| wire.validate_shape(w))?;
                }
            },
            Check::Collection(node) => {
                let fields = Fields::of(node, &["collection", "element", "bound"], w.bounds)?;
                fixed_with::<KindWire, _>(fields.require("collection")?, w, |_| Ok(()))?;
                if let Some(bound) = fields.get("bound") {
                    fixed_with::<BoundWire, _>(bound, w, |wire| wire.read().map(|_| ()))?;
                }
                work.push(Check::Type(fields.require("element")?));
            }
        }
    }
    Ok(())
}

/// Validate the closed kernel Boolean value form used as a comparison
/// record's deciding element.
#[ix_trace_rs::string_edge]
/// Validate a Boolean deciding element without reconstructing it.
pub fn validate_boolean_element_shape(
    node: NodeRef<'_>,
    w: &WireLimits<'_>,
) -> Result<(), ValueWireError> {
    let fields = Fields::of(node, &["kind", "value"], w.bounds)?;
    if string_of(fields.require("kind")?)? != "boolean"
        || !matches!(fields.require("value")?.node(), Node::Bool(_))
    {
        return Err(malformed("a comparison result is not a Boolean"));
    }
    Ok(())
}

/// One pending step of [`decode_element`].
enum Decode<'d, 'k> {
    /// Decode a value.
    Value(NodeRef<'d>),
    /// Decode a value type.
    Type(NodeRef<'d>),
    /// Decode a collection type.
    Collection(NodeRef<'d>),
    /// Build an `option` value from its decoded payload type and payload.
    OptionValue { present: bool },
    /// Build a record or tuple value from its decoded present slots.
    CompositeValue {
        declaration: &'k CompositeDeclaration,
        slots: Vec<SlotKind>,
        _scratch: StorageLease,
    },
    /// Build a collection value from its decoded type and elements.
    CollectionValue { count: usize },
    /// Build an `option` type from its decoded payload type.
    OptionType,
    /// Build a collection type from its decoded element type.
    CollectionType {
        kind: CollectionKind,
        bound: Option<CardinalityBound>,
    },
    /// Make the decoded collection type a value type.
    WrapCollection,
}

/// Which slot of a composite a document names.
#[derive(Clone, Copy)]
enum SlotKind {
    Present,
    Absent,
    Null,
}

fn reserve_decode_capacity<T>(
    values: &mut Vec<T>,
    additional: usize,
    scratch: &mut StorageLease,
) -> Result<(), ValueWireError> {
    if values.capacity().saturating_sub(values.len()) >= additional {
        return Ok(());
    }
    let needed = values
        .len()
        .checked_add(additional)
        .ok_or(ValueWireError::Value("deciding-element capacity"))?;
    let capacity = values
        .capacity()
        .checked_mul(2)
        .unwrap_or(needed)
        .max(needed)
        .max(4);
    let old_bytes = core::alloc::Layout::array::<T>(values.capacity())
        .map_err(|_| ValueWireError::Value("deciding-element capacity"))?
        .size();
    let new_bytes = core::alloc::Layout::array::<T>(capacity)
        .map_err(|_| ValueWireError::Value("deciding-element capacity"))?
        .size();
    let total = scratch
        .bytes()
        .checked_sub(filament_exact::length_amount(old_bytes))
        .and_then(|bytes| bytes.checked_add(filament_exact::length_amount(new_bytes)))
        .ok_or(ValueWireError::Value("deciding-element capacity"))?;
    scratch.resize(total)?;
    values
        .try_reserve_exact(capacity.saturating_sub(values.len()))
        .map_err(|_| {
            ValueWireError::Stopped(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: new_bytes,
            }))
        })?;
    Ok(())
}

fn reserve_decode_exact<T>(
    values: &mut Vec<T>,
    length: usize,
    scratch: &mut StorageLease,
) -> Result<(), ValueWireError> {
    if values.capacity() >= length {
        return Ok(());
    }
    let old_bytes = core::alloc::Layout::array::<T>(values.capacity())
        .map_err(|_| ValueWireError::Value("deciding-element capacity"))?
        .size();
    let new_bytes = core::alloc::Layout::array::<T>(length)
        .map_err(|_| ValueWireError::Value("deciding-element capacity"))?
        .size();
    let total = scratch
        .bytes()
        .checked_sub(filament_exact::length_amount(old_bytes))
        .and_then(|bytes| bytes.checked_add(filament_exact::length_amount(new_bytes)))
        .ok_or(ValueWireError::Value("deciding-element capacity"))?;
    scratch.resize(total)?;
    values
        .try_reserve_exact(length.saturating_sub(values.len()))
        .map_err(|_| {
            ValueWireError::Stopped(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: new_bytes,
            }))
        })?;
    Ok(())
}

fn push_decode<T>(
    values: &mut Vec<T>,
    value: T,
    scratch: &mut StorageLease,
) -> Result<(), ValueWireError> {
    reserve_decode_capacity(values, 1, scratch)?;
    values.push(value);
    Ok(())
}

/// FR-269: the deciding element `node` holds, decoded on an explicit heap
/// stack so a value or type of any depth reads in constant host stack. A
/// form missing a member, holding a member it does not define or holding one
/// of the wrong kind refuses, as the serde-read forms do.
/// Reconstruct a value against the actual admitted declaration environment.
pub fn decode_element(
    node: NodeRef<'_>,
    keys: ValueWireContext<'_>,
) -> Result<Value, ValueWireError> {
    match decode_typed_element(node, keys, false)? {
        DecodedElement::Value(value) => Ok(value),
        DecodedElement::Type(_) => Err(ValueWireError::Shape("expected a value element")),
    }
}

/// Decode one typed element as a `ValueType` against the admitted package.
pub fn decode_type_element(
    node: NodeRef<'_>,
    keys: ValueWireContext<'_>,
) -> Result<ValueType, ValueWireError> {
    match decode_typed_element(node, keys, true)? {
        DecodedElement::Type(value_type) => Ok(value_type),
        DecodedElement::Value(_) => Err(ValueWireError::Shape("expected a type element")),
    }
}

enum DecodedElement {
    Value(Value),
    Type(ValueType),
}

fn decode_typed_element(
    node: NodeRef<'_>,
    keys: ValueWireContext<'_>,
    root_is_type: bool,
) -> Result<DecodedElement, ValueWireError> {
    let limits = keys.limits();
    let w = &limits;
    let mut scratch = w.storage.reserve(0)?;
    let mut pending = Vec::new();
    push_decode(
        &mut pending,
        if root_is_type {
            Decode::Type(node)
        } else {
            Decode::Value(node)
        },
        &mut scratch,
    )?;
    let mut values: Vec<Value> = Vec::new();
    let mut types: Vec<ValueType> = Vec::new();
    let mut collections: Vec<CollectionType> = Vec::new();
    let underflow = || malformed("a deciding-element form lacks a part it needs");
    while let Some(step) = pending.pop() {
        w.bounds.poll()?;
        match step {
            Decode::Value(node) => match kind_of(node) {
                Some("option") => {
                    let fields = Fields::of_reserved(
                        node,
                        &["kind", "payload_type", "payload"],
                        w.bounds,
                        &mut scratch,
                    )?;
                    let payload = fields.get("payload");
                    push_decode(
                        &mut pending,
                        Decode::OptionValue {
                            present: payload.is_some(),
                        },
                        &mut scratch,
                    )?;
                    if let Some(payload) = payload {
                        push_decode(&mut pending, Decode::Value(payload), &mut scratch)?;
                    }
                    push_decode(
                        &mut pending,
                        Decode::Type(fields.require("payload_type")?),
                        &mut scratch,
                    )?;
                }
                Some("composite") => {
                    let fields = Fields::of_reserved(
                        node,
                        &["kind", "declaration", "slots"],
                        w.bounds,
                        &mut scratch,
                    )?;
                    let declaration =
                        keys.composite(string_of(fields.require("declaration")?)?, "declaration")?;
                    let Node::Array(items) = fields.require("slots")?.node() else {
                        return Err(malformed("a composite's slots are not an array"));
                    };
                    let mut kinds = Vec::new();
                    let mut kinds_scratch = w.storage.reserve(0)?;
                    let mut present = Vec::new();
                    let mut present_scratch = w.storage.reserve(0)?;
                    for slot in items.clone() {
                        w.bounds.poll()?;
                        let slot_fields =
                            Fields::of_reserved(slot, &["slot", "value"], w.bounds, &mut scratch)?;
                        let value = slot_fields.get("value");
                        match (string_of(slot_fields.require("slot")?)?, value) {
                            ("present", Some(_)) => {
                                push_decode(&mut kinds, SlotKind::Present, &mut kinds_scratch)?;
                                push_decode(
                                    &mut present,
                                    slot_fields.require("value")?,
                                    &mut present_scratch,
                                )?;
                            }
                            ("absent", None) => {
                                push_decode(&mut kinds, SlotKind::Absent, &mut kinds_scratch)?
                            }
                            ("null", None) => {
                                push_decode(&mut kinds, SlotKind::Null, &mut kinds_scratch)?
                            }
                            _ => {
                                return Err(malformed(
                                    "a composite slot is not present, absent or null",
                                ));
                            }
                        }
                    }
                    push_decode(
                        &mut pending,
                        Decode::CompositeValue {
                            declaration,
                            slots: kinds,
                            _scratch: kinds_scratch,
                        },
                        &mut scratch,
                    )?;
                    for value in present.into_iter().rev() {
                        w.bounds.poll()?;
                        push_decode(&mut pending, Decode::Value(value), &mut scratch)?;
                    }
                }
                Some("collection") => {
                    let fields = Fields::of_reserved(
                        node,
                        &["kind", "type", "elements"],
                        w.bounds,
                        &mut scratch,
                    )?;
                    let Node::Array(elements) = fields.require("elements")?.node() else {
                        return Err(malformed("a collection's elements are not an array"));
                    };
                    let mut admitted_elements = Vec::new();
                    let mut elements_scratch = w.storage.reserve(0)?;
                    for element in elements {
                        w.bounds.poll()?;
                        push_decode(&mut admitted_elements, element, &mut elements_scratch)?;
                    }
                    push_decode(
                        &mut pending,
                        Decode::CollectionValue {
                            count: admitted_elements.len(),
                        },
                        &mut scratch,
                    )?;
                    for element in admitted_elements.into_iter().rev() {
                        w.bounds.poll()?;
                        push_decode(&mut pending, Decode::Value(element), &mut scratch)?;
                    }
                    push_decode(
                        &mut pending,
                        Decode::Collection(fields.require("type")?),
                        &mut scratch,
                    )?;
                }
                _ => push_decode(
                    &mut values,
                    fixed_with::<ScalarWire, _>(node, w, |wire| wire.read(keys))?,
                    &mut scratch,
                )?,
            },
            Decode::Type(node) => match kind_of(node) {
                Some("option") => {
                    let fields =
                        Fields::of_reserved(node, &["kind", "payload"], w.bounds, &mut scratch)?;
                    push_decode(&mut pending, Decode::OptionType, &mut scratch)?;
                    push_decode(
                        &mut pending,
                        Decode::Type(fields.require("payload")?),
                        &mut scratch,
                    )?;
                }
                Some("collection") => {
                    let fields =
                        Fields::of_reserved(node, &["kind", "type"], w.bounds, &mut scratch)?;
                    push_decode(&mut pending, Decode::WrapCollection, &mut scratch)?;
                    push_decode(
                        &mut pending,
                        Decode::Collection(fields.require("type")?),
                        &mut scratch,
                    )?;
                }
                _ => push_decode(
                    &mut types,
                    fixed_with::<TypeLeafWire, _>(node, w, |wire| wire.read(keys))?,
                    &mut scratch,
                )?,
            },
            Decode::Collection(node) => {
                let fields = Fields::of_reserved(
                    node,
                    &["collection", "element", "bound"],
                    w.bounds,
                    &mut scratch,
                )?;
                let kind = fixed_with::<KindWire, _>(fields.require("collection")?, w, |wire| {
                    Ok(wire.read())
                })?;
                let bound = fields
                    .get("bound")
                    .map(|bound| fixed_with::<BoundWire, _>(bound, w, |wire| wire.read()))
                    .transpose()?;
                push_decode(
                    &mut pending,
                    Decode::CollectionType { kind, bound },
                    &mut scratch,
                )?;
                push_decode(
                    &mut pending,
                    Decode::Type(fields.require("element")?),
                    &mut scratch,
                )?;
            }
            Decode::OptionType => {
                let payload = types.pop().ok_or_else(underflow)?;
                push_decode(
                    &mut types,
                    refined(ValueType::option(payload, w.bounds, w.storage), "option")?,
                    &mut scratch,
                )?;
            }
            Decode::CollectionType { kind, bound } => {
                let element = types.pop().ok_or_else(underflow)?;
                push_decode(
                    &mut collections,
                    CollectionType::new(kind, element, bound),
                    &mut scratch,
                )?;
            }
            Decode::WrapCollection => {
                let collection = collections.pop().ok_or_else(underflow)?;
                push_decode(
                    &mut types,
                    refined(
                        ValueType::collection(collection, w.bounds, w.storage),
                        "collection",
                    )?,
                    &mut scratch,
                )?;
            }
            Decode::OptionValue { present } => {
                let payload = if present {
                    Some(values.pop().ok_or_else(underflow)?)
                } else {
                    None
                };
                let payload_type = types.pop().ok_or_else(underflow)?;
                let value = match payload {
                    None => completed(
                        OptionValue::construct(payload_type, None, w.bounds, w.storage),
                        "payload",
                    )?,
                    // FR-359 item 5: admitted by conformance under the
                    // package's environment, so a child of the payload's
                    // record keeps its own declaration.
                    Some(payload) => {
                        if !admitted(keys.types(), &payload_type, &payload, "payload", w)? {
                            return Err(ValueWireError::Value("payload"));
                        }
                        completed(
                            OptionValue::construct_admitted(
                                payload_type,
                                Some(payload),
                                w.bounds,
                                w.storage,
                            ),
                            "payload",
                        )?
                    }
                };
                push_decode(&mut values, value, &mut scratch)?;
            }
            Decode::CompositeValue {
                declaration,
                slots,
                _scratch,
            } => {
                let mut present = 0_usize;
                for slot in &slots {
                    w.bounds.poll()?;
                    if matches!(slot, SlotKind::Present) {
                        present += 1;
                    }
                }
                let mut fields = Vec::new();
                let mut fields_scratch = w.storage.reserve(0)?;
                reserve_decode_exact(&mut fields, slots.len(), &mut fields_scratch)?;
                if values.len() < present {
                    return Err(underflow());
                }
                for slot in slots.into_iter().rev() {
                    w.bounds.poll()?;
                    let field = match slot {
                        SlotKind::Present => values.pop().map(FieldValue::Present),
                        SlotKind::Absent => Some(FieldValue::Absent),
                        SlotKind::Null => Some(FieldValue::Null),
                    }
                    .ok_or_else(underflow)?;
                    fields.push(field);
                }
                fields.reverse();
                push_decode(
                    &mut values,
                    keys.shaped(declaration, fields, fields_scratch)?,
                    &mut scratch,
                )?;
            }
            Decode::CollectionValue { count } => {
                let collection_type = collections.pop().ok_or_else(underflow)?;
                if values.len() < count {
                    return Err(underflow());
                }
                let mut elements = Vec::new();
                let mut elements_scratch = w.storage.reserve(0)?;
                reserve_decode_capacity(&mut elements, count, &mut elements_scratch)?;
                for _ in 0..count {
                    w.bounds.poll()?;
                    elements.push(values.pop().ok_or_else(underflow)?);
                }
                elements.reverse();
                // Each element is admitted by conformance (FR-359 item 5);
                // forming checks the bound, and a collapsed duplicate means
                // the document listed one twice.
                if !all_fit(
                    elements.iter().map(|element| {
                        admitted(
                            keys.types(),
                            collection_type.element(),
                            element,
                            "elements",
                            w,
                        )
                    }),
                    || w.bounds.poll().map_err(ValueWireError::from),
                )? {
                    return Err(ValueWireError::Value("elements"));
                }
                match completed(
                    form(&collection_type, elements, w.bounds, w.storage),
                    "elements",
                )? {
                    Value::Collection(formed) if formed.elements().len() == count => {
                        push_decode(&mut values, Value::Collection(formed), &mut scratch)?;
                    }
                    _ => return Err(ValueWireError::Value("elements")),
                }
            }
        }
    }
    if root_is_type {
        match (types.pop(), types.is_empty(), values.is_empty(), collections.is_empty()) {
            (Some(value_type), true, true, true) => Ok(DecodedElement::Type(value_type)),
            _ => Err(underflow()),
        }
    } else {
        match (values.pop(), values.is_empty(), types.is_empty(), collections.is_empty()) {
            (Some(value), true, true, true) => Ok(DecodedElement::Value(value)),
            _ => Err(underflow()),
        }
    }
}

#[cfg(test)]
mod membership_tests {
    use super::*;
    use filament_semantic_value::declaration::{
        EnvironmentFailure, EnvironmentLimit, EnvironmentLimitKind,
    };
    /// A storage failure in a membership answer is reported as the storage
    /// failure, not read as a value outside its type; a `false` before it
    /// stops the walk first, as the `all` it replaces did.
    #[test]
    fn storage_failure_is_not_a_false_membership_answer() {
        let failure = EnvironmentFailure::Limit(EnvironmentLimit::new(
            EnvironmentLimitKind::AncestorSteps,
            4,
            5,
        ));
        let storage = || {
            Err(ValueWireError::Storage {
                member: "slots",
                failure: failure.clone(),
            })
        };
        assert!(matches!(
            all_fit([Ok(true), storage()].into_iter(), || Ok(())),
            Err(ValueWireError::Storage {
                member: "slots",
                ..
            })
        ));
        assert!(matches!(
            all_fit([Ok(false), storage()].into_iter(), || Ok(())),
            Ok(false)
        ));
        assert!(matches!(
            all_fit([Ok(true), Ok(true)].into_iter(), || Ok(())),
            Ok(true)
        ));
    }
}
