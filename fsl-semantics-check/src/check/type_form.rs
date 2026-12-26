// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolves a `fsl_forms::TypeForm` -- S2's syntactic declared type, with no
//! semantic identity (ADR-011 §1's stage table; §2.2 row E2) -- to the
//! kernel `ValueType` at E3 (ADR-013 O-14/C-26: "Checked type node ->
//! kernel `ValueType` (FSL checker)").
//!
//! Bound literals are read in the grammar's own spellings (`fsl-cst`'s
//! `RoundingMode` and `TextProfile` productions: `nearest-even`,
//! `unicode-scalars`, `nfc`, ...). Resolution reports a [`TypeFormError`]:
//! the typed [`TypeFormFault`] and the span of the type form it concerns.
//! The FR-091 assembler reports that as its own error; every other caller
//! goes through [`resolve_type_form`], which refuses through the existing
//! check diagnostics (`CheckCause::MissingName`/`AmbiguousName`, or
//! `CheckCause::IllTyped(IllTypedCause::TypeMismatch)` for a malformed
//! bound or argument), never a new catalog code.
//!
//! Names resolve through [`TypeNames`]: the package [`Scope`], or the
//! assembler's own table of the unit's declarations while it is still
//! building the package.

use std::marker::PhantomData;
use std::ops::ControlFlow;

use super::check::SourceScope;
use super::exact_ops::Exact;
use super::refusal::{CheckCause, SemanticCheckRefusal};
use filament_exact::{
    BoundedQuantityType, CardinalityBound, CarriedQuantityType, CollectionKind, CollectionType,
    DecimalType, EffectiveId, FloatType, IeeeWidth, IllTypedCause, Integer, IntegerInterval,
    MapType, Outcome, Quantity, QuantityCarrier, RationalDomain, RoundingMode, SemanticStop, Stop,
    TextProfile, TextType, UnitId, ValueType,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::quantity::{
    convert_quantity, ConvertedValue, IdentifiedUnit, QuantityTarget, QuantityUnit, UnitQuantity,
};
use filament_semantic_value::unit::NominalUnitNode;
use fsl_forms::{BuiltinType, IntegerLiteral, NameForm, TypeForm, TypeFormHead};
use fsl_foundation::Span;
use ix_trace_rs::implements;

/// What a qualified type name resolves against.
pub(crate) trait TypeNames {
    /// The bounds and storage the types these names resolve are built under.
    fn exact(&self) -> Exact<'_>;

    /// Every type `name` binds, in resolution order. Empty when it binds
    /// none; more than one is ambiguous.
    fn named_types(&self, name: &str) -> &[ValueType];

    /// Keep the authored occurrence of the declaration selected by this lookup.
    fn observe_type(&self, _name: &NameForm, _value_type: &ValueType) {}

    /// Observe the admitted declaration namespace at a type form.
    fn observe_type_site(&self, _span: Span) {}

    /// Keep a genuine unbound decision at the original type token.
    fn observe_missing_type(&self, _name: &NameForm) {}

    /// Observe the object namespace at the inner token of an authored reference type.
    fn observe_object_type(&self, _name: &NameForm, _object: Option<&EffectiveId>) {}

    /// The object type named `name`, by its effective identity.
    fn object_type_named(&self, name: &str) -> Option<EffectiveId>;

    /// The unit declared under `name`, in the unit namespace (FSpec FR-142
    /// "Quantity type reference"): only `Quantity<u>` looks here.
    fn unit_named(&self, name: &str) -> Option<UnitId>;

    /// The source declarations that make a bare unit name ambiguous, if any.
    /// The `Quantity<u>` caller reports this at the name use.
    fn ambiguous_unit_name(&self, _name: &str) -> Option<&[Span]> {
        None
    }

    /// The identities of the selected packages that declare a unit of the
    /// bare name `name`, in selection order: what an unresolved unit name
    /// reports (FR-505-AC-12).
    fn unit_packages(&self, _name: &str) -> Vec<String> {
        Vec::new()
    }

    /// The package a step identity type (FSpec FR-828) is minted in, when
    /// this resolution is a temporal clause's capture type, the one place
    /// the reserved identity types are admitted.
    fn step_identity_package(&self) -> Option<&str> {
        None
    }

    /// Whether `name` names a selected package's Rational value type with
    /// no constraints (FR-505-AC-6), which has no checked type and no
    /// canonical-key row (FSpec FR-144-AC-33).
    fn unbounded_rational(&self, _name: &str) -> bool {
        false
    }

    /// `read` of the admitted unit `id` available to source type
    /// expressions; `None` when no admitted unit has that id.
    fn with_unit<T>(&self, _id: UnitId, _read: impl FnOnce(&QuantityUnit) -> T) -> Option<T> {
        None
    }

    /// `read` of `quantity` against the admitted units; `None` when no
    /// admitted unit is its unit.
    fn with_quantity<T>(
        &self,
        _quantity: &Quantity,
        _read: impl FnOnce(UnitQuantity<'_>) -> T,
    ) -> Option<T> {
        None
    }

    /// `read` of the admitted nominal dimension or unit metadata retained by
    /// its owner.
    fn with_nominal_node<T>(
        &self,
        _key: &filament_exact::NodeKey,
        _read: impl FnOnce(&NominalUnitNode) -> T,
    ) -> Option<T> {
        None
    }

    /// Record a newly formed unit, or identify one already held by this scope.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of recording it.
    fn retain_unit(&self, unit: IdentifiedUnit) -> Result<UnitId, Stop> {
        Ok(unit.id())
    }
}

impl TypeNames for SourceScope<'_> {
    fn exact(&self) -> Exact<'_> {
        self.exact
    }

    fn named_types(&self, name: &str) -> &[ValueType] {
        SourceScope::named_types(self, name)
    }

    fn object_type_named(&self, name: &str) -> Option<EffectiveId> {
        SourceScope::object_type_named(self, name)
    }

    fn observe_object_type(&self, name: &NameForm, object: Option<&EffectiveId>) {
        self.observe_source_reference_type(name, object);
    }

    fn with_unit<T>(&self, id: UnitId, read: impl FnOnce(&QuantityUnit) -> T) -> Option<T> {
        self.scope.types().units().get(id).map(read)
    }

    fn with_quantity<T>(
        &self,
        quantity: &Quantity,
        read: impl FnOnce(UnitQuantity<'_>) -> T,
    ) -> Option<T> {
        self.scope.types().units().resolve(quantity).map(read)
    }

    fn with_nominal_node<T>(
        &self,
        key: &filament_exact::NodeKey,
        read: impl FnOnce(&NominalUnitNode) -> T,
    ) -> Option<T> {
        self.scope.types().units().nominal_node(key).map(read)
    }

    fn unit_named(&self, name: &str) -> Option<UnitId> {
        SourceScope::unit_named(self, name)
    }

    fn unit_packages(&self, name: &str) -> Vec<String> {
        SourceScope::unit_packages(self, name)
    }

    fn unbounded_rational(&self, name: &str) -> bool {
        SourceScope::unbounded_rational(self, name)
    }
}

/// A declaration's type names, with the reserved step identity types of
/// `package` admitted: what a temporal clause's capture type resolves
/// through (FSpec FR-828 "Surface syntax").
pub(crate) struct CaptureTypeNames<'a> {
    names: SourceScope<'a>,
    package: &'a str,
}

impl<'a> CaptureTypeNames<'a> {
    /// `names`, admitting the identity types minted in `package`.
    pub(crate) fn new(names: SourceScope<'a>, package: &'a str) -> Self {
        Self { names, package }
    }
}

impl TypeNames for CaptureTypeNames<'_> {
    fn exact(&self) -> Exact<'_> {
        self.names.exact()
    }

    fn named_types(&self, name: &str) -> &[ValueType] {
        self.names.named_types(name)
    }

    fn object_type_named(&self, name: &str) -> Option<EffectiveId> {
        self.names.object_type_named(name)
    }

    fn observe_object_type(&self, name: &NameForm, object: Option<&EffectiveId>) {
        self.names.observe_source_reference_type(name, object);
    }

    fn unit_named(&self, name: &str) -> Option<UnitId> {
        self.names.unit_named(name)
    }

    fn unit_packages(&self, name: &str) -> Vec<String> {
        self.names.unit_packages(name)
    }

    fn unbounded_rational(&self, name: &str) -> bool {
        self.names.unbounded_rational(name)
    }

    fn with_unit<T>(&self, id: UnitId, read: impl FnOnce(&QuantityUnit) -> T) -> Option<T> {
        self.names.with_unit(id, read)
    }

    fn with_quantity<T>(
        &self,
        quantity: &Quantity,
        read: impl FnOnce(UnitQuantity<'_>) -> T,
    ) -> Option<T> {
        self.names.with_quantity(quantity, read)
    }

    fn with_nominal_node<T>(
        &self,
        key: &filament_exact::NodeKey,
        read: impl FnOnce(&NominalUnitNode) -> T,
    ) -> Option<T> {
        self.names.with_nominal_node(key, read)
    }

    fn step_identity_package(&self) -> Option<&str> {
        Some(self.package)
    }
}

/// Which integer of a type form or an expression lies outside i128.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IntegerSite {
    /// An `Int[lo, hi]` type form's lower bound.
    Lower,
    /// An `Int[lo, hi]` type form's upper bound.
    Upper,
    /// An integer literal of an expression.
    Literal,
    /// An explicit quantity type unit exponent.
    UnitExponent,
}

/// The i128 limit an integer crosses.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum I128Limit {
    /// `i128::MIN`, crossed by a value below the range.
    Min,
    /// `i128::MAX`, crossed by a value above the range.
    Max,
}

/// FR-091's `IntegerOutsideI128` cause: an integer bound or literal outside
/// `i128::MIN..=i128::MAX`. The span of the type form or literal is carried
/// by the refusal that holds this cause.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct IntegerOutsideI128 {
    /// The bound or literal it is.
    pub site: IntegerSite,
    /// The integer as written, as its canonical decimal string.
    pub value: String,
    /// The limit it crosses.
    pub limit: I128Limit,
}

impl IntegerOutsideI128 {
    /// `Some` when the literal `value` lies outside `i128::MIN..=i128::MAX`.
    /// The literal's canonical spelling is read as written: one past either
    /// limit has more digits or a larger magnitude than i128 holds.
    #[ix_trace_rs::string_edge]
    pub(crate) fn of(site: IntegerSite, value: &IntegerLiteral) -> Option<Self> {
        let text = value.as_str();
        if text.parse::<i128>().is_ok() {
            return None;
        }
        let limit = if text.starts_with('-') {
            I128Limit::Min
        } else {
            I128Limit::Max
        };
        Some(Self {
            site,
            value: text.to_owned(),
            limit,
        })
    }
}

/// Why a type form did not resolve.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeFormFault {
    /// An unqualified name binds no type.
    MissingName(String),
    /// A qualified name binds no type.
    MissingQualifiedName(fsl_forms::NameForm),
    /// A bare unit name the compiling unit does not declare (FR-505-AC-12),
    /// with the selected packages that declare a unit of that name.
    UnresolvedUnitName {
        /// The name as written.
        name: String,
        /// The identities of the declaring packages, in selection order.
        packages: Vec<String>,
    },
    /// A bare `Quantity<u>` name has more than one unit declaration.
    AmbiguousUnitName {
        /// The name as written.
        name: String,
        /// The span of each candidate unit declaration's name.
        candidates: Vec<Span>,
    },
    /// The qualified name binds more than one type.
    AmbiguousName(String),
    /// A bound is missing, is not a number or a grammar spelling, or the
    /// form has the wrong number of type arguments.
    Malformed,
    /// A map key is not a scalar type (FR-680).
    IneligibleMapKey,
    /// An `Int` or `Rational` interval whose lower bound is above its
    /// upper bound (`IntegerInterval`'s own refusal).
    EmptyInterval,
    /// An `Int` bound outside `i128::MIN..=i128::MAX` (FR-091).
    IntegerOutsideI128(IntegerOutsideI128),
    /// A `Rational` denominator interval that reaches below one
    /// (`RationalDomain`'s own refusal).
    DenominatorBelowOne,
    /// A `Decimal` whose bounds or scales are out of order
    /// (`DecimalType`'s own refusal).
    MalformedDecimal,
    /// A `Text` minimum above its maximum (`TextType`'s own refusal).
    EmptyTextBounds,
    /// A collection cardinality minimum above its maximum
    /// (`CardinalityBound`'s own refusal).
    EmptyCardinality,
    /// The `Clock` type, which S2 builds (FR-393) and no S3 check resolves
    /// yet (FR-230).
    ClockNotChecked,
    /// A reserved step identity type (FSpec FR-828) named outside a
    /// temporal clause's capture type.
    StepIdentityOutsideCapture,
    /// A quantity unit operation rejected by the owning quantity core.
    UnitArithmetic(IllTypedCause),
    /// A compound unit identity refused its bounded structural encoding.
    UnitIdentity(filament_semantic_value::semantic_node::IdentityRefusal),
    /// The kernel stopped building the type: cancellation, a value limit,
    /// a storage bound or an allocator denial.
    Stopped(Stop),
}

/// A [`TypeFormFault`] and the span of the type form it concerns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TypeFormError {
    /// Why the form did not resolve.
    pub fault: TypeFormFault,
    /// The span of the form (or nested argument form) it concerns.
    pub span: Span,
}

impl TypeFormError {
    /// This error as a check refusal at `location`.
    #[implements("FR-091-AC-44")]
    fn into_refusal(self, location: &Location) -> SemanticCheckRefusal {
        let cause = match self.fault {
            TypeFormFault::MissingName(name) => CheckCause::MissingName(name),
            TypeFormFault::MissingQualifiedName(name) => CheckCause::MissingQualifiedName(name),
            TypeFormFault::UnresolvedUnitName { name, packages } => {
                CheckCause::UnresolvedUnitName { name, packages }
            }
            TypeFormFault::AmbiguousUnitName { name, .. } => CheckCause::AmbiguousName {
                name,
                loci: vec![location.clone()],
            },
            TypeFormFault::AmbiguousName(name) => CheckCause::AmbiguousName {
                name,
                loci: vec![location.clone()],
            },
            TypeFormFault::IneligibleMapKey | TypeFormFault::StepIdentityOutsideCapture => {
                CheckCause::IllTyped(IllTypedCause::OperatorIneligible)
            }
            TypeFormFault::IntegerOutsideI128(outside) => CheckCause::IntegerOutsideI128(outside),
            TypeFormFault::ClockNotChecked => CheckCause::TimedNotChecked {
                construct: super::refusal::TimedConstruct::Clock,
                span: self.span,
            },
            TypeFormFault::UnitArithmetic(_) => {
                return SemanticCheckRefusal::ill_typed(
                    location,
                    IllTypedCause::OperatorIneligible,
                );
            }
            TypeFormFault::UnitIdentity(cause) => CheckCause::Identity(cause),
            TypeFormFault::Stopped(stop) => {
                return super::stage_exec::stop_refusal(location, &stop);
            }
            TypeFormFault::Malformed
            | TypeFormFault::EmptyInterval
            | TypeFormFault::DenominatorBelowOne
            | TypeFormFault::MalformedDecimal
            | TypeFormFault::EmptyTextBounds
            | TypeFormFault::EmptyCardinality => {
                return SemanticCheckRefusal::ill_typed(location, IllTypedCause::TypeMismatch);
            }
        };
        SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(cause),
        }
    }
}

/// The native value type a spelling names (FR-091): `String`, `UUID`,
/// `Timestamp`, `Bytes` and `JsonObject` are unreserved names, so the native
/// type is one candidate beside the declared forms of the same name.
#[ix_trace_rs::string_edge]
pub(crate) fn native_scalar_named(name: &str) -> Option<ValueType> {
    match name {
        "String" => Some(ValueType::String),
        "UUID" => Some(ValueType::Uuid),
        "Timestamp" => Some(ValueType::Timestamp),
        "Bytes" => Some(ValueType::Bytes),
        "JsonObject" => Some(ValueType::JsonObject),
        _ => None,
    }
}

/// Whether a source name has a native type candidate, including contextual Duration.
#[ix_trace_rs::string_edge]
#[implements("FR-091-AC-79")]
pub(crate) fn is_native_scalar_name(name: &str) -> bool {
    name == "Duration" || native_scalar_named(name).is_some()
}

/// Duration is the compilation unit's declared seconds unit, with no new value type.
#[implements("FR-091-AC-79")]
fn duration_type(names: &impl TypeNames, form: &TypeForm) -> Result<ValueType, TypeFormError> {
    let seconds = TypeForm::new(TypeFormHead::Name(NameForm::new("s", form.span)), form.span);
    let id = quantity_unit(names, &seconds)?;
    let eligible = names
        .with_unit(id.clone(), |unit| {
            let QuantityUnit::Declared(unit) = unit else {
                return false;
            };
            let scale = unit.canonical().scale();
            scale.is_integer()
                && *scale.numerator() == Integer::one()
                && unit.canonical().offset().is_zero()
                && names
                    .with_nominal_node(&unit.dimension_node(), |dimension| {
                        super::time_units::is_base_time_dimension(dimension)
                            && dimension.key.package() == unit.key().package()
                    })
                    .unwrap_or(false)
        })
        .unwrap_or(false);
    if !eligible {
        return Err(fault(
            form,
            TypeFormFault::UnitArithmetic(IllTypedCause::OperatorIneligible),
        ));
    }
    Ok(ValueType::Quantity(id))
}

/// Resolve a qualified type name against `names`: an alias, a record or
/// tuple, an enum, a model object type, or one of the native scalar
/// spellings. A name that binds more than one of these is ambiguous.
#[implements("FR-091-AC-79")]
fn named_type(
    names: &impl TypeNames,
    name: &fsl_forms::NameForm,
    form: &TypeForm,
) -> Result<ValueType, TypeFormError> {
    if name.name == "Duration" {
        return if names.named_types(&name.name).is_empty() {
            duration_type(names, form)
        } else {
            Err(fault(form, TypeFormFault::AmbiguousName(name.name.clone())))
        };
    }
    if let Some(kind) = crate::check::step_read::identity_named(&name.name) {
        let exact = names.exact();
        return names
            .step_identity_package()
            .ok_or_else(|| fault(form, TypeFormFault::StepIdentityOutsideCapture))
            .and_then(|package| {
                crate::check::step_read::identity_value_type(
                    kind,
                    package,
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(|stop| stopped(form, stop))
            });
    }
    let native = native_scalar_named(&name.name);
    match (names.named_types(&name.name), native) {
        ([], None) => {
            names.observe_missing_type(name);
            let missing = if name.is_qualified() {
                TypeFormFault::MissingQualifiedName(name.clone())
            } else {
                TypeFormFault::MissingName(name.name.clone())
            };
            Err(fault(form, missing))
        }
        ([], Some(native)) => Ok(native),
        ([value_type], None) => {
            names.observe_type(name, value_type);
            let exact = names.exact();
            value_type
                .checked_copy(exact.bounds(), exact.storage())
                .map_err(|stop| stopped(form, stop))
        }
        _ => Err(fault(form, TypeFormFault::AmbiguousName(name.name.clone()))),
    }
}

/// Resolve a qualified type name against `scope`'s declared aliases,
/// composites, enums and object types: an alias, a record or tuple, an
/// enum, or a model object type. `allInstances<T>(p)`/`lookup<T>(p, r)`
/// (FR-153) name their queried type `T` this way (ADR-013 O-11: "name ->
/// node id by the checker only"), resolving to `ValueType::Reference`.
pub(crate) fn resolve_named_type(
    names: &impl TypeNames,
    name: &str,
    location: &Location,
) -> Result<ValueType, SemanticCheckRefusal> {
    let span = Span { start: 0, end: 0 };
    let name = NameForm::new(name, span);
    let form = TypeForm::new(TypeFormHead::Name(name.clone()), span);
    named_type(names, &name, &form).map_err(|error| error.into_refusal(location))
}

fn bound_text(form: &TypeForm, index: usize) -> Result<&str, TypeFormError> {
    form.bounds
        .get(index)
        .map(String::as_str)
        .ok_or_else(|| malformed(form))
}

/// The `Rational` type a builtin `Rational` form writes. A leaf builder that
/// never re-enters [`resolve_builtin`], so a `Quantity` carrier reads it
/// without a call cycle (FR-356 Behavior 5).
fn rational_leaf(form: &TypeForm, exact: Exact<'_>) -> Result<RationalDomain, TypeFormError> {
    RationalDomain::construct(
        interval(form, 0, exact)?,
        interval(form, 2, exact)?,
        exact.bounds(),
        exact.storage(),
    )
    .map_err(|stop| match stop {
        Stop::Semantic(SemanticStop::NonPositiveDenominatorBound) => {
            fault(form, TypeFormFault::DenominatorBelowOne)
        }
        stop => stopped(form, stop),
    })
}

/// The `Decimal` type a builtin `Decimal` form writes; see [`rational_leaf`].
fn decimal_leaf(form: &TypeForm, exact: Exact<'_>) -> Result<DecimalType, TypeFormError> {
    let lower = bound_integer(form, 0, exact)?;
    let upper = bound_integer(form, 1, exact)?;
    let min_scale = bound_u64(form, 2)?;
    let max_scale = bound_u64(form, 3)?;
    let rounding = match form.bounds.get(4) {
        Some(text) => parse_rounding_mode(text).ok_or_else(|| malformed(form))?,
        None => RoundingMode::default(),
    };
    DecimalType::from_bounds(
        lower,
        upper,
        min_scale,
        max_scale,
        rounding,
        exact.bounds(),
        exact.storage(),
    )
    .map_err(|stop| stopped(form, stop))?
    .map_err(|_| fault(form, TypeFormFault::MalformedDecimal))
}

/// A collection or population form writes either no bound (the unbounded
/// type, FR-333) or exactly `count` of them; any other count is malformed.
fn optional_bounds(form: &TypeForm, count: usize) -> Result<(), TypeFormError> {
    match form.bounds.len() {
        0 => Ok(()),
        written if written == count => Ok(()),
        _ => Err(malformed(form)),
    }
}

fn bound_literal(form: &TypeForm, index: usize) -> Result<IntegerLiteral, TypeFormError> {
    IntegerLiteral::parse(bound_text(form, index)?).ok_or_else(|| malformed(form))
}

fn bound_integer(
    form: &TypeForm,
    index: usize,
    exact: Exact<'_>,
) -> Result<Integer, TypeFormError> {
    bound_literal(form, index)?
        .to_integer(exact.bounds(), exact.storage())
        .map_err(|stop| stopped(form, stop))
}

fn bound_u64(form: &TypeForm, index: usize) -> Result<u64, TypeFormError> {
    bound_text(form, index)?
        .parse()
        .map_err(|_| malformed(form))
}

/// A rounding mode as the grammar spells it (`fsl-cst` `RoundingMode`).
#[ix_trace_rs::string_edge]
pub(crate) fn parse_rounding_mode(text: &str) -> Option<RoundingMode> {
    match text {
        "exact" => Some(RoundingMode::Exact),
        "toward-zero" => Some(RoundingMode::TowardZero),
        "toward-positive" => Some(RoundingMode::TowardPositive),
        "toward-negative" => Some(RoundingMode::TowardNegative),
        "nearest-even" => Some(RoundingMode::NearestEven),
        "nearest-away" => Some(RoundingMode::NearestAway),
        _ => None,
    }
}

/// A text profile as the grammar spells it (`fsl-cst` `TextProfile`).
#[ix_trace_rs::string_edge]
fn parse_text_profile(text: &str) -> Option<TextProfile> {
    match text {
        "unicode-scalars" => Some(TextProfile::UnicodeScalars),
        "nfc" => Some(TextProfile::Nfc),
        "nfd" => Some(TextProfile::Nfd),
        "nfkc" => Some(TextProfile::Nfkc),
        "nfkd" => Some(TextProfile::Nfkd),
        "binary-utf8" => Some(TextProfile::BinaryUtf8),
        _ => None,
    }
}

fn only_argument(form: &TypeForm) -> Result<&TypeForm, TypeFormError> {
    match form.arguments.as_slice() {
        [argument] => Ok(argument),
        _ => Err(malformed(form)),
    }
}

fn interval(
    form: &TypeForm,
    lower: usize,
    exact: Exact<'_>,
) -> Result<IntegerInterval, TypeFormError> {
    IntegerInterval::construct(
        bound_integer(form, lower, exact)?,
        bound_integer(form, lower + 1, exact)?,
        exact.bounds(),
        exact.storage(),
    )
    .map_err(|stop| match stop {
        Stop::Semantic(SemanticStop::EmptyIntegerInterval) => {
            fault(form, TypeFormFault::EmptyInterval)
        }
        stop => stopped(form, stop),
    })
}

/// An `Int[lo, hi]` form's interval, each bound inside i128 (FR-091). The
/// lower bound is judged before the upper.
fn int_interval(form: &TypeForm, exact: Exact<'_>) -> Result<IntegerInterval, TypeFormError> {
    for (index, site) in [(0, IntegerSite::Lower), (1, IntegerSite::Upper)] {
        if let Some(outside) = IntegerOutsideI128::of(site, &bound_literal(form, index)?) {
            return Err(fault(form, TypeFormFault::IntegerOutsideI128(outside)));
        }
    }
    interval(form, 0, exact)
}

/// `Float32[mode]`/`Float64[mode]`; the bare spelling is strict `exact`
/// (FR-091-OQ-4).
fn float_type(form: &TypeForm, width: IeeeWidth) -> Result<ValueType, TypeFormError> {
    let rounding = match form.bounds.first() {
        Some(text) => parse_rounding_mode(text).ok_or_else(|| malformed(form))?,
        None => RoundingMode::Exact,
    };
    Ok(ValueType::Float(FloatType::new(width, rounding)))
}

/// What one type form needs before its own type can be built: nothing (a
/// leaf, resolved already), or the type of its one argument.
#[allow(clippy::large_enum_variant)] // a boxed ValueType would bypass the storage budget
enum Step<'f> {
    /// A form with no type argument, already resolved.
    Leaf(ValueType),
    /// `Option<T>`: wraps its argument's type.
    Option {
        form: &'f TypeForm,
        argument: &'f TypeForm,
    },
    /// A collection: builds its element's type into a collection type with
    /// this form's cardinality bounds.
    Collection {
        kind: CollectionKind,
        form: &'f TypeForm,
        argument: &'f TypeForm,
    },
    /// A source `Map<K, V>`: builds its key and value types.
    Map {
        form: &'f TypeForm,
        key: &'f TypeForm,
        values: &'f TypeForm,
    },
}

#[implements("FR-650-AC-10")]
fn resolve_builtin<'f>(
    names: &impl TypeNames,
    builtin: BuiltinType,
    form: &'f TypeForm,
) -> Result<Step<'f>, TypeFormError> {
    let exact = names.exact();
    let leaf = match builtin {
        BuiltinType::Boolean => Ok(ValueType::Boolean),
        BuiltinType::Integer => Ok(ValueType::Integer),
        BuiltinType::Int => {
            optional_bounds(form, 2)?;
            int_interval(form, exact).map(ValueType::Int)
        }
        BuiltinType::Rational => rational_leaf(form, exact).map(ValueType::Rational),
        BuiltinType::Decimal => decimal_leaf(form, exact).map(ValueType::Decimal),
        BuiltinType::Float32 => float_type(form, IeeeWidth::Binary32),
        BuiltinType::Float64 => float_type(form, IeeeWidth::Binary64),
        BuiltinType::Text => {
            let min = bound_u64(form, 0)?;
            let max = bound_u64(form, 1)?;
            let profile = match form.bounds.get(2) {
                Some(text) => parse_text_profile(text).ok_or_else(|| malformed(form))?,
                None => TextProfile::UnicodeScalars,
            };
            TextType::new(min, max, profile)
                .map(ValueType::Text)
                .map_err(|_| fault(form, TypeFormFault::EmptyTextBounds))
        }
        BuiltinType::Option => {
            return Ok(Step::Option {
                form,
                argument: only_argument(form)?,
            });
        }
        BuiltinType::Map => {
            let [key, values] = form.arguments.as_slice() else {
                return Err(malformed(form));
            };
            // FSpec FR-144-AC-33: the unbounded `Rational` has no
            // canonical-key row, so it is no key, refused at the key type.
            if let TypeFormHead::Name(name) = &key.head {
                if names.unbounded_rational(&name.name) {
                    return Err(fault(key, TypeFormFault::IneligibleMapKey));
                }
            }
            return Ok(Step::Map { form, key, values });
        }
        BuiltinType::Clock => Err(fault(form, TypeFormFault::ClockNotChecked)),
        BuiltinType::Reference => {
            let target = only_argument(form)?;
            if is_clock_type_form(target) {
                return Ok(Step::Leaf(
                    crate::model::clock_reference::clock_reference_type(),
                ));
            }
            let TypeFormHead::Name(name) = &target.head else {
                return Err(malformed(form));
            };
            let object = names.object_type_named(&name.name);
            names.observe_object_type(name, object.as_ref());
            object.map(ValueType::Reference).ok_or_else(|| {
                let cause = if name.is_qualified() {
                    TypeFormFault::MissingQualifiedName(name.clone())
                } else {
                    TypeFormFault::MissingName(name.name.clone())
                };
                fault(target, cause)
            })
        }
        BuiltinType::Quantity => {
            let (target, carrier) = match form.arguments.as_slice() {
                [target] => (target, None),
                [target, carrier] => (target, Some(carrier)),
                _ => return Err(malformed(form)),
            };
            let unit = quantity_unit(names, target)?;
            match carrier {
                None => match &form.quantity_bounds {
                    None => Ok(ValueType::Quantity(unit)),
                    Some(quantity_bounds) => {
                        let (minimum, maximum) = quantity_bounds.as_ref();
                        let minimum = quantity_bound(names, minimum, &unit)?;
                        let maximum = quantity_bound(names, maximum, &unit)?;
                        if exact
                            .rational_less(maximum.magnitude(), minimum.magnitude())
                            .map_err(|stop| stopped(form, stop))?
                        {
                            return Err(fault(form, TypeFormFault::Malformed));
                        }
                        let bounded = BoundedQuantityType::construct(
                            unit,
                            Some(minimum),
                            Some(maximum),
                            exact.bounds(),
                            exact.storage(),
                        )
                        .map_err(|stop| match stop {
                            Stop::Semantic(SemanticStop::MalformedBoundedQuantityType) => {
                                fault(form, TypeFormFault::Malformed)
                            }
                            stop => stopped(form, stop),
                        })?;
                        ValueType::bounded_quantity(bounded, exact.bounds(), exact.storage())
                            .map_err(|stop| stopped(form, stop))
                    }
                },
                Some(_) if form.quantity_bounds.is_some() => Err(malformed(form)),
                Some(carrier) => carried_quantity_type(unit, carrier, exact).and_then(|carried| {
                    ValueType::carried_quantity(carried, exact.bounds(), exact.storage())
                        .map_err(|stop| stopped(form, stop))
                }),
            }
        }
    };
    leaf.map(Step::Leaf)
}

/// Read one authored quantity bound and express it in the declared unit.
#[implements("FR-650-AC-10")]
fn quantity_bound(
    names: &impl TypeNames,
    bound: &fsl_forms::QuantityForm,
    target_id: &UnitId,
) -> Result<Quantity, TypeFormError> {
    let exact = names.exact();
    let source_id = names.unit_named(&bound.unit.name).ok_or_else(|| {
        let fault = if bound.unit.is_qualified() {
            TypeFormFault::MissingQualifiedName(bound.unit.clone())
        } else {
            TypeFormFault::UnresolvedUnitName {
                name: bound.unit.name.clone(),
                packages: names.unit_packages(&bound.unit.name),
            }
        };
        TypeFormError {
            fault,
            span: bound.unit.span,
        }
    })?;
    let magnitude =
        super::probabilistic::exact_value(&bound.magnitude, 65_536, exact).map_err(|fault| {
            TypeFormError {
                fault: match fault {
                    super::probabilistic::ExactFault::Stopped(stop) => TypeFormFault::Stopped(stop),
                    super::probabilistic::ExactFault::ZeroDenominator
                    | super::probabilistic::ExactFault::AboveCeiling { .. } => {
                        TypeFormFault::Malformed
                    }
                },
                span: bound.magnitude.span,
            }
        })?;
    let source_quantity = Quantity::new(magnitude, source_id);
    let error = |fault| TypeFormError {
        fault,
        span: bound.span,
    };
    let converted = names
        .with_quantity(&source_quantity, |source| {
            names.with_unit(target_id.clone(), |target| {
                convert_quantity(
                    source,
                    target,
                    &QuantityTarget::Exact,
                    exact.bounds(),
                    exact.storage(),
                )
            })
        })
        .flatten()
        .ok_or_else(|| malformed(&TypeForm::name(bound.unit.name.clone(), bound.unit.span)))?
        .map_err(|_| error(TypeFormFault::Malformed))?;
    let converted = match converted {
        Outcome::Completed(converted) => converted,
        Outcome::Stopped(stop) => return Err(error(TypeFormFault::Stopped(stop))),
    };
    let ConvertedValue::Exact(magnitude) = converted.value() else {
        return Err(error(TypeFormFault::Malformed));
    };
    let magnitude = exact
        .copy_rational(magnitude)
        .map_err(|stop| error(TypeFormFault::Stopped(stop)))?;
    Ok(Quantity::new(magnitude, target_id.clone()))
}

/// Whether `form` spells the native `Clock` type. A `Clock` nested in
/// `Reference<Clock>` is a `QualifiedName` in S2, while a bare `Clock` is a
/// builtin type form.
pub(crate) fn is_clock_type_form(form: &TypeForm) -> bool {
    matches!(&form.head, TypeFormHead::Builtin(BuiltinType::Clock))
        || matches!(
            &form.head,
            TypeFormHead::Name(name) if !name.is_qualified() && name.name == "Clock"
        )
}

/// Resolve each named factor, including factors raised to zero.
#[implements("FR-091-AC-44")]
pub(super) fn quantity_unit(
    names: &impl TypeNames,
    target: &TypeForm,
) -> Result<UnitId, TypeFormError> {
    use filament_semantic_value::quantity::{
        evaluate_quantity_unit, result_unit, QuantityOperation, QuantityRefusal, UnitOperation,
    };
    let exact = names.exact();
    let (bounds, storage) = (exact.bounds(), exact.storage());
    let resolve = |name: &NameForm| {
        if !name.is_qualified() {
            if let Some(candidates) = names.ambiguous_unit_name(&name.name) {
                return Err(TypeFormError {
                    fault: TypeFormFault::AmbiguousUnitName {
                        name: name.name.clone(),
                        candidates: candidates.to_vec(),
                    },
                    span: name.span,
                });
            }
        }
        names.unit_named(&name.name).ok_or_else(|| {
            let cause = if name.is_qualified() {
                TypeFormFault::MissingQualifiedName(name.clone())
            } else {
                TypeFormFault::UnresolvedUnitName {
                    name: name.name.clone(),
                    packages: names.unit_packages(&name.name),
                }
            };
            TypeFormError {
                fault: cause,
                span: name.span,
            }
        })
    };
    let terms = match &target.head {
        TypeFormHead::Name(name) => return resolve(name),
        TypeFormHead::UnitExpression(terms) if !terms.is_empty() => terms,
        _ => return Err(malformed(target)),
    };
    let stop = |stop| stopped(target, stop);
    let mut result: Option<IdentifiedUnit> = None;
    for term in terms {
        let id = resolve(&term.name)?;
        let exponent = match &term.exponent {
            Some((literal, span)) => {
                if let Some(outside) = IntegerOutsideI128::of(IntegerSite::UnitExponent, literal) {
                    return Err(TypeFormError {
                        fault: TypeFormFault::IntegerOutsideI128(outside),
                        span: *span,
                    });
                }
                literal.to_integer(bounds, storage).map_err(stop)?
            }
            None => Integer::one(),
        };
        let probe = Quantity::new(exact.rational_one().map_err(stop)?, id);
        let powered = names
            .with_quantity(&probe, |base| {
                evaluate_quantity_unit(
                    QuantityOperation::Power(base, &exponent),
                    exact.canonical_limits(),
                    bounds,
                    storage,
                )
            })
            .ok_or_else(|| malformed(target))?
            .map_err(|refusal| {
                fault(
                    target,
                    match refusal {
                        QuantityRefusal::IllTyped(cause) => {
                            TypeFormFault::UnitArithmetic(cause.cause)
                        }
                        QuantityRefusal::Identity(cause) => TypeFormFault::UnitIdentity(cause),
                    },
                )
            })?;
        let (_, powered) = match powered {
            Outcome::Completed(powered) => powered,
            Outcome::Stopped(halt) => return Err(stop(halt)),
        };
        result = Some(match result {
            None => powered,
            Some(previous) => {
                let unit = result_unit(
                    UnitOperation::Multiply,
                    previous.unit(),
                    powered.unit(),
                    bounds,
                    storage,
                )
                .map_err(stop)?
                .map_err(|cause| fault(target, TypeFormFault::UnitArithmetic(cause.cause)))?;
                IdentifiedUnit::new(unit, exact.canonical_limits(), bounds, storage)
                    .map_err(stop)?
                    .map_err(|cause| fault(target, TypeFormFault::UnitIdentity(cause)))?
            }
        });
    }
    let id = names
        .retain_unit(result.ok_or_else(|| malformed(target))?)
        .map_err(stop)?;
    if names.with_unit(id.clone(), |_| ()).is_none() {
        return Err(malformed(target));
    }
    Ok(id)
}

/// Resolve `Quantity<u, C>`'s bounded scalar carrier. The `Int` spelling may
/// add a rounding mode because an integer type by itself has no rounding
/// metadata; an omitted mode is exact. It reads a `Decimal` or `Rational`
/// carrier through the leaf builders, so it does not re-enter
/// [`resolve_builtin`] (FR-356 Behavior 5).
fn carried_quantity_type(
    unit: UnitId,
    form: &TypeForm,
    exact: Exact<'_>,
) -> Result<CarriedQuantityType, TypeFormError> {
    let carrier = match &form.head {
        TypeFormHead::Builtin(BuiltinType::Int) if form.arguments.is_empty() => {
            if !matches!(form.bounds.len(), 2 | 3) {
                return Err(malformed(form));
            }
            let domain = int_interval(form, exact)?;
            let rounding = match form.bounds.get(2) {
                Some(text) => parse_rounding_mode(text).ok_or_else(|| malformed(form))?,
                None => RoundingMode::Exact,
            };
            QuantityCarrier::Integer { domain, rounding }
        }
        TypeFormHead::Builtin(BuiltinType::Decimal) if form.arguments.is_empty() => {
            optional_bounds(form, 5)?;
            QuantityCarrier::Decimal(decimal_leaf(form, exact)?)
        }
        TypeFormHead::Builtin(BuiltinType::Rational) if form.arguments.is_empty() => {
            optional_bounds(form, 4)?;
            QuantityCarrier::Rational(rational_leaf(form, exact)?)
        }
        _ => return Err(malformed(form)),
    };
    Ok(CarriedQuantityType::new(unit, carrier))
}

/// The object type `T` of a `Population<T>[N]` form, by its effective
/// identity, or `None` for any other form. FR-094 builds the population's
/// type node from `T`, which `ValueType::Population` does not carry; a `T`
/// that names no object type refuses `ill_typed`/`type-mismatch`.
pub(crate) fn population_target(
    names: &impl TypeNames,
    form: &TypeForm,
    location: &Location,
) -> Result<Option<EffectiveId>, SemanticCheckRefusal> {
    if !matches!(form.head, TypeFormHead::Population) {
        return Ok(None);
    }
    let argument = only_argument(form).map_err(|error| error.into_refusal(location))?;
    match &resolve_type_form(names, argument, location)? {
        ValueType::Reference(target) => Ok(Some(target.clone())),
        _ => Err(SemanticCheckRefusal::ill_typed(
            location,
            IllTypedCause::TypeMismatch,
        )),
    }
}

/// Resolve a syntactic `TypeForm` (S2) to the kernel `ValueType` (E3,
/// ADR-013 O-14/C-26) against `names`, reporting the fault and the span of
/// the form it concerns.
///
/// `Population<T>[N]` (FR-153) resolves to `ValueType::Population(N)`: the
/// kernel type carries only the declared maximum, and `allInstances<T>(p)`/
/// `lookup<T>(p, r)` name `T` at their own call site, so `T` is carried as
/// syntax but not resolved here.
pub(crate) fn resolve_form(
    names: &impl TypeNames,
    form: &TypeForm,
) -> Result<ValueType, TypeFormError> {
    let mut resolver = Resolver {
        names,
        resolved: Vec::new(),
        forms: PhantomData,
        #[cfg(test)]
        gauge: crate::stack_peak::Gauge::new("resolve_form"),
    };
    match filament_walk::walk(&mut resolver, form) {
        ControlFlow::Continue(()) => resolver.resolved.pop().ok_or_else(|| malformed(form)),
        ControlFlow::Break(error) => Err(error),
    }
}

/// One type form's head: a leaf resolves at once; `Option` and a
/// collection wait for their argument.
fn resolve_head<'f>(names: &impl TypeNames, form: &'f TypeForm) -> Result<Step<'f>, TypeFormError> {
    names.observe_type_site(form.span);
    match &form.head {
        TypeFormHead::Builtin(builtin) => resolve_builtin(names, *builtin, form),
        TypeFormHead::Collection(kind) => Ok(Step::Collection {
            kind: *kind,
            form,
            argument: only_argument(form)?,
        }),
        TypeFormHead::Population => {
            optional_bounds(form, 1)?;
            let maximum = form
                .bounds
                .first()
                .map(|_| bound_u64(form, 0))
                .transpose()?;
            Ok(Step::Leaf(ValueType::Population(maximum)))
        }
        TypeFormHead::Name(name) => named_type(names, name, form).map(Step::Leaf),
        TypeFormHead::UnitExpression(_) => Err(malformed(form)),
    }
}

/// [`resolve_form`]'s walk (ADR-030): each form's exit builds its type from
/// its argument's, which the argument's own exit left on `resolved`, so a
/// type nested to any depth resolves on a constant native stack. The heap
/// stack grows by one frame per type form, which S1 charged as a node.
struct Resolver<'n, 'f, N> {
    names: &'n N,
    resolved: Vec<ValueType>,
    forms: PhantomData<&'f TypeForm>,
    #[cfg(test)]
    gauge: crate::stack_peak::Gauge,
}

impl<'f, N: TypeNames> filament_walk::Walk for Resolver<'_, 'f, N> {
    type Node = &'f TypeForm;
    type Frame = Step<'f>;
    type Stop = TypeFormError;

    fn enter(
        &mut self,
        form: &'f TypeForm,
        children: &mut filament_walk::Children<'_, &'f TypeForm>,
    ) -> ControlFlow<TypeFormError, Step<'f>> {
        let step = match resolve_head(self.names, form) {
            Ok(step) => step,
            Err(error) => return ControlFlow::Break(error),
        };
        match &step {
            Step::Leaf(_) => {
                #[cfg(test)]
                self.gauge.enter(0);
            }
            Step::Option { argument, .. } | Step::Collection { argument, .. } => {
                #[cfg(test)]
                self.gauge.enter(1);
                children.push(argument);
            }
            Step::Map { key, values, .. } => {
                #[cfg(test)]
                self.gauge.enter(2);
                children.push(key);
                children.push(values);
            }
        }
        ControlFlow::Continue(step)
    }

    fn exit(&mut self, step: Step<'f>) -> ControlFlow<TypeFormError> {
        #[cfg(test)]
        {
            self.gauge.exit();
            crate::stack_peak::note("resolve_form_built", self.resolved.len());
        }
        match self.build(step) {
            Ok(resolved) => {
                self.resolved.push(resolved);
                ControlFlow::Continue(())
            }
            Err(error) => ControlFlow::Break(error),
        }
    }
}

impl<N: TypeNames> Resolver<'_, '_, N> {
    /// The type `step` names, its argument's type taken from `resolved`.
    #[implements("FR-1040-AC-11")]
    fn build(&mut self, step: Step<'_>) -> Result<ValueType, TypeFormError> {
        let exact = self.names.exact();
        match step {
            Step::Leaf(resolved) => Ok(resolved),
            Step::Option { form, .. } => {
                let inner = self.resolved.pop().ok_or_else(|| malformed(form))?;
                ValueType::option(inner, exact.bounds(), exact.storage())
                    .map_err(|stop| stopped(form, stop))
            }
            Step::Collection { kind, form, .. } => {
                let element = self.resolved.pop().ok_or_else(|| malformed(form))?;
                optional_bounds(form, 2)?;
                let bound = if form.bounds.is_empty() {
                    None
                } else {
                    let minimum = bound_u64(form, 0)?;
                    let maximum = bound_u64(form, 1)?;
                    Some(
                        CardinalityBound::new(minimum, maximum)
                            .map_err(|_| fault(form, TypeFormFault::EmptyCardinality))?,
                    )
                };
                ValueType::collection(
                    CollectionType::new(kind, element, bound),
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(|stop| stopped(form, stop))
            }
            Step::Map { form, .. } => {
                let values = self.resolved.pop().ok_or_else(|| malformed(form))?;
                let key = self.resolved.pop().ok_or_else(|| malformed(form))?;
                optional_bounds(form, 2)?;
                let bound = if form.bounds.is_empty() {
                    None
                } else {
                    let minimum = bound_u64(form, 0)?;
                    let maximum = bound_u64(form, 1)?;
                    Some(
                        CardinalityBound::new(minimum, maximum)
                            .map_err(|_| fault(form, TypeFormFault::EmptyCardinality))?,
                    )
                };
                let scalar_key = matches!(
                    &key,
                    ValueType::Boolean
                        | ValueType::Integer
                        | ValueType::Int(_)
                        | ValueType::Rational(_)
                        | ValueType::Decimal(_)
                        | ValueType::Float(_)
                        | ValueType::Text(_)
                        | ValueType::String
                        | ValueType::Uuid
                        | ValueType::Timestamp
                        | ValueType::ClockReference
                        | ValueType::Enum(_)
                );
                if !scalar_key {
                    return Err(fault(
                        form.arguments.first().unwrap_or(form),
                        TypeFormFault::IneligibleMapKey,
                    ));
                }
                let map = MapType::new(key, values, bound)
                    .map_err(|_| fault(form, TypeFormFault::Malformed))?;
                ValueType::map(map, exact.bounds(), exact.storage())
                    .map_err(|stop| stopped(form, stop))
            }
        }
    }
}

/// Resolve a syntactic `TypeForm` against the package `scope`, refusing at
/// `location` (see the module doc).
pub(crate) fn resolve_type_form(
    names: &impl TypeNames,
    form: &TypeForm,
    location: &Location,
) -> Result<ValueType, SemanticCheckRefusal> {
    resolve_form(names, form).map_err(|error| error.into_refusal(location))
}

/// `form`'s type, `None` when it names none; a stop resolving it is the
/// stop, never a type that does not resolve.
pub(crate) fn resolve_type_or_stop(
    names: &impl TypeNames,
    form: &TypeForm,
) -> Result<Option<ValueType>, Stop> {
    match resolve_form(names, form) {
        Ok(resolved) => Ok(Some(resolved)),
        Err(TypeFormError {
            fault: TypeFormFault::Stopped(stop),
            ..
        }) => Err(stop),
        Err(_) => Ok(None),
    }
}

/// Attaches a typed fault to its source type form.
fn fault(form: &TypeForm, fault: TypeFormFault) -> TypeFormError {
    TypeFormError {
        fault,
        span: form.span,
    }
}

/// Builds the malformed type-form fault.
fn malformed(form: &TypeForm) -> TypeFormError {
    fault(form, TypeFormFault::Malformed)
}

/// The kernel stop that ended building `form`'s type.
fn stopped(form: &TypeForm, stop: Stop) -> TypeFormError {
    fault(form, TypeFormFault::Stopped(stop))
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use crate::check::check::Scope;
    use crate::check::family::fixtures::{empty_scope, root_location, scope_with};
    use filament_exact::CollectionKind;
    use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};
    use ix_trace_rs::trace;

    const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

    /// Names one unit, `m`, built under roomy fixture bounds.
    struct OneUnit {
        unit: UnitId,
        exec: crate::check::stage_exec::StageExec,
    }

    impl OneUnit {
        fn new(unit: UnitId) -> Self {
            Self {
                unit,
                exec: crate::check::stage_exec::StageExec::roomy(),
            }
        }
    }

    impl TypeNames for OneUnit {
        fn exact(&self) -> Exact<'_> {
            Exact::new(self.exec.bounds(), self.exec.storage())
        }

        fn named_types(&self, _name: &str) -> &[ValueType] {
            &[]
        }

        fn object_type_named(&self, _name: &str) -> Option<EffectiveId> {
            None
        }

        fn unit_named(&self, name: &str) -> Option<UnitId> {
            (name == "m").then(|| self.unit.clone())
        }
    }

    fn quantity_form(carrier: TypeForm) -> TypeForm {
        TypeForm::builtin(BuiltinType::Quantity, SPAN)
            .with_arguments(vec![TypeForm::name("m", SPAN), carrier])
    }

    /// FR-091-AC-11 (TC-398 step 3): the assembler's resolution `match` has
    /// no catch-all arm, neither `_` nor a bare binding.
    #[ix_trace_rs::trace("FR-091-AC-11", "TC-398")]
    #[test]
    fn resolve_form_has_no_catch_all_arm() {
        use syn::visit::Visit;
        struct Finder(Vec<usize>);
        impl<'ast> Visit<'ast> for Finder {
            fn visit_expr_match(&mut self, expression: &'ast syn::ExprMatch) {
                for arm in &expression.arms {
                    if matches!(arm.pat, syn::Pat::Wild(_) | syn::Pat::Ident(_)) {
                        self.0
                            .push(syn::spanned::Spanned::span(&arm.pat).start().line);
                    }
                }
                syn::visit::visit_expr_match(self, expression);
            }
        }
        let file = syn::parse_file(include_str!("type_form.rs")).expect("type_form.rs parses");
        let function = file
            .items
            .iter()
            .find_map(|item| match item {
                syn::Item::Fn(function) if function.sig.ident == "resolve_head" => Some(function),
                _ => None,
            })
            .expect("fn resolve_head exists");
        let mut finder = Finder(Vec::new());
        finder.visit_item_fn(function);
        assert!(
            finder.0.is_empty(),
            "resolve_head has a catch-all arm at lines {:?}",
            finder.0
        );
    }

    /// `resolve_form`'s task stack and its result stack each grow by at
    /// most one entry per type form, and S1 charged at least one CST node
    /// per type form: a 1,000-deep `Option` and a 1,000-deep `Sequence`
    /// peak within the form count.
    #[ix_trace_rs::trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn resolve_form_stacks_grow_within_the_form_count() {
        const DEPTH: usize = 1_000;
        let mut option = builtin(BuiltinType::Integer, &[]);
        let mut sequence = builtin(BuiltinType::Integer, &[]);
        for _ in 0..DEPTH {
            option = TypeForm::builtin(BuiltinType::Option, SPAN).with_arguments(vec![option]);
            sequence = TypeForm::new(TypeFormHead::Collection(CollectionKind::Sequence), SPAN)
                .with_arguments(vec![sequence])
                .with_bounds(vec!["0".to_owned(), "1".to_owned()]);
        }
        for form in [option, sequence] {
            resolve(&form).expect("a deep type resolves");
            for stack in ["resolve_form", "resolve_form_built"] {
                let peak = crate::stack_peak::take(stack);
                assert!(peak > 0, "{stack} was not used");
                assert!(peak <= DEPTH + 1, "{stack} peaked at {peak}");
            }
        }
    }

    /// FR-680-AC-3 (TC-1822): a source map resolves its scalar key, value and
    /// cardinality bound; a collection key is refused as operator-ineligible.
    #[trace("FR-680-AC-3", "TC-1822")]
    #[test]
    fn source_map_type_resolves_and_requires_a_scalar_key() {
        let map = TypeForm::builtin(BuiltinType::Map, SPAN)
            .with_arguments(vec![
                builtin(BuiltinType::Int, &["0", "3"]),
                builtin(BuiltinType::Integer, &[]),
            ])
            .with_bounds(vec!["0".to_owned(), "4".to_owned()]);
        let resolved = resolve(&map).expect("a bounded source map with scalar key resolves");
        let ValueType::Map(resolved) = &resolved else {
            panic!("map type, not {resolved:?}");
        };
        assert_eq!(
            resolved.key(),
            &ValueType::Int(
                crate::check::test_exact::exact()
                    .interval(Integer::from(0_i64), Integer::from(3_i64))
                    .expect("ordered bounds"),
            )
        );
        assert_eq!(resolved.values(), &ValueType::Integer);
        assert_eq!(
            resolved.bound(),
            Some(CardinalityBound::new(0, 4).expect("ordered bounds"))
        );

        let nested_key = TypeForm::new(TypeFormHead::Collection(CollectionKind::Sequence), SPAN)
            .with_arguments(vec![builtin(BuiltinType::Integer, &[])]);
        let invalid = TypeForm::builtin(BuiltinType::Map, SPAN)
            .with_arguments(vec![nested_key, builtin(BuiltinType::Integer, &[])]);
        let refusal = resolve(&invalid).expect_err("a collection map key is refused");
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::OperatorIneligible)
            ),
            "unexpected cause: {:?}",
            refusal.cause
        );
    }

    /// Native clock-place references are scalar Map keys under FR-1040-AC-11.
    #[ix_trace_rs::trace("TC-3084", "FR-1040-AC-11")]
    #[test]
    fn source_map_type_accepts_clock_reference_keys() {
        let clock_reference = TypeForm::builtin(BuiltinType::Reference, SPAN)
            .with_arguments(vec![builtin(BuiltinType::Clock, &[])]);
        let map = TypeForm::builtin(BuiltinType::Map, SPAN)
            .with_arguments(vec![clock_reference, builtin(BuiltinType::Boolean, &[])])
            .with_bounds(vec!["0".to_owned(), "2".to_owned()]);

        let resolved = resolve(&map).expect("Reference<Clock> is a scalar map key");
        let ValueType::Map(resolved) = &resolved else {
            panic!("map type, not {resolved:?}");
        };
        assert_eq!(resolved.key(), &ValueType::ClockReference);
    }

    fn builtin(builtin: BuiltinType, bounds: &[&str]) -> TypeForm {
        TypeForm::builtin(builtin, SPAN)
            .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
    }

    fn resolve_in(scope: &Scope, form: &TypeForm) -> Result<ValueType, SemanticCheckRefusal> {
        resolve_type_form(
            &scope.in_source(None, crate::check::test_exact::exact()),
            form,
            &root_location(),
        )
    }

    fn resolve(form: &TypeForm) -> Result<ValueType, SemanticCheckRefusal> {
        resolve_in(&empty_scope(), form)
    }

    fn assert_mismatch(form: &TypeForm) {
        let refusal = resolve(form).expect_err("the form is malformed");
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::TypeMismatch)
            ),
            "{form:?} refused with {:?}",
            refusal.cause
        );
    }

    fn object_type(name: &str) -> TypeEnvironment {
        crate::check::test_exact::type_environment(
            [],
            [ObjectTypeDeclaration::new(
                crate::check::test_exact::effective_id(None, "fixture", "o7"),
                name,
                Vec::new(),
            )],
        )
    }

    /// FR-091-OQ-4 (TC-405): `Float32[mode]`/`Float64[mode]` resolve to a
    /// float type carrying the mode; a bare float is strict `exact`.
    #[ix_trace_rs::trace("FR-091-AC-19", "TC-405")]
    #[test]
    fn float_types_carry_their_rounding_mode() {
        let float = |form: &TypeForm| match resolve(form).expect("a float type resolves") {
            ValueType::Float(float) => (float.width(), float.rounding()),
            other => panic!("a float type, not {other:?}"),
        };
        assert_eq!(
            float(&builtin(BuiltinType::Float64, &["nearest-even"])),
            (IeeeWidth::Binary64, RoundingMode::NearestEven)
        );
        assert_eq!(
            float(&builtin(BuiltinType::Float32, &["toward-zero"])),
            (IeeeWidth::Binary32, RoundingMode::TowardZero)
        );
        assert_eq!(
            float(&builtin(BuiltinType::Float64, &[])),
            (IeeeWidth::Binary64, RoundingMode::Exact)
        );
        assert_mismatch(&builtin(BuiltinType::Float64, &["NearestEven"]));
    }

    /// Bound literals use the grammar's own spellings (`fsl-cst`
    /// `RoundingMode`, `TextProfile`); the Rust variant names are not
    /// language spellings and are refused.
    #[test]
    fn bounds_resolve_in_the_grammars_spellings_only() {
        let decimal = resolve(&builtin(
            BuiltinType::Decimal,
            &["0", "100", "0", "2", "nearest-even"],
        ))
        .expect("nearest-even is a grammar rounding mode");
        let ValueType::Decimal(ref decimal) = decimal else {
            panic!("a decimal type, not {decimal:?}");
        };
        assert_eq!(decimal.rounding(), RoundingMode::NearestEven);
        let text = resolve(&builtin(BuiltinType::Text, &["1", "5", "nfc"]))
            .expect("nfc is a grammar text profile");
        let ValueType::Text(text) = text else {
            panic!("a text type, not {text:?}");
        };
        assert_eq!(text.profile(), TextProfile::Nfc);
        assert_mismatch(&builtin(
            BuiltinType::Decimal,
            &["0", "100", "0", "2", "NearestEven"],
        ));
        assert_mismatch(&builtin(BuiltinType::Text, &["1", "5", "Nfc"]));
        assert_mismatch(&builtin(BuiltinType::Text, &["1", "5", "unicode"]));
    }

    /// FR-497-AC-1: carrier bounds and rounding are part of the carried
    /// quantity type identity; an omitted Int mode means exact.
    #[ix_trace_rs::trace("FR-497-AC-1", "TC-1287")]
    #[test]
    fn carried_quantity_resolution_retains_carrier_identity() {
        let unit = UnitId::Declared(
            crate::check::test_exact::node_key_of(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".to_owned())],
                1,
            )
            .expect("a fixture node key is well formed"),
        );
        let names = OneUnit::new(unit.clone());
        let int_form = |bounds: &[&str]| {
            TypeForm::builtin(BuiltinType::Int, SPAN)
                .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
        };
        let exact = resolve_form(&names, &quantity_form(int_form(&["-2", "2"])))
            .expect("a bounded Int carrier resolves");
        let nearest = resolve_form(
            &names,
            &quantity_form(int_form(&["-2", "2", "nearest-even"])),
        )
        .expect("an Int carrier may carry a rounding mode");
        let decimal = resolve_form(
            &names,
            &quantity_form(
                TypeForm::builtin(BuiltinType::Decimal, SPAN).with_bounds(
                    ["0", "1", "0", "4", "nearest-even"]
                        .into_iter()
                        .map(str::to_owned)
                        .collect(),
                ),
            ),
        )
        .expect("a bounded Decimal carrier resolves");
        let rational = resolve_form(
            &names,
            &quantity_form(
                TypeForm::builtin(BuiltinType::Rational, SPAN).with_bounds(
                    ["-3", "7", "1", "12"]
                        .into_iter()
                        .map(str::to_owned)
                        .collect(),
                ),
            ),
        )
        .expect("a bounded Rational carrier resolves with exact mode");

        let ValueType::CarriedQuantity(exact) = &exact else {
            panic!("carried quantity, not {exact:?}");
        };
        assert_eq!(exact.unit(), &unit);
        assert_eq!(
            exact.carrier(),
            &QuantityCarrier::Integer {
                domain: crate::check::test_exact::exact()
                    .interval(Integer::from(-2_i64), Integer::from(2_i64))
                    .expect("ordered bounds"),
                rounding: RoundingMode::Exact,
            }
        );
        assert_ne!(
            exact.as_ref(),
            match &nearest {
                ValueType::CarriedQuantity(nearest) => nearest.as_ref(),
                other => panic!("carried quantity, not {other:?}"),
            }
        );
        assert!(matches!(
            &decimal,
            ValueType::CarriedQuantity(carried)
                if matches!(carried.carrier(), QuantityCarrier::Decimal(decimal)
                    if decimal.rounding() == RoundingMode::NearestEven)
        ));
        assert!(matches!(
            &rational,
            ValueType::CarriedQuantity(carried)
                if matches!(carried.carrier(), QuantityCarrier::Rational(domain)
                    if domain.numerator().lower() == &Integer::from(-3_i64)
                        && domain.numerator().upper() == &Integer::from(7_i64)
                        && domain.denominator().lower() == &Integer::one()
                        && domain.denominator().upper() == &Integer::from(12_i64))
        ));
    }

    /// FR-497-AC-1/2: bounded Int, Decimal and Rational forms are carriers;
    /// bare numeric types and inverted bounds refuse.
    #[ix_trace_rs::trace(
        "FR-497-AC-1",
        "FR-497-AC-2",
        "TC-1287",
        "FSpec-TC-187",
        "FSpec-FR-142-AC-27"
    )]
    #[test]
    fn carried_quantity_rejects_unbounded_or_invalid_carriers() {
        let names = OneUnit::new(UnitId::Declared(
            crate::check::test_exact::node_key_of(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".to_owned())],
                1,
            )
            .expect("a fixture node key is well formed"),
        ));
        let bare_integer = quantity_form(TypeForm::builtin(BuiltinType::Integer, SPAN));
        assert!(resolve_form(&names, &bare_integer).is_err());
        let bare_decimal = quantity_form(TypeForm::builtin(BuiltinType::Decimal, SPAN));
        assert!(resolve_form(&names, &bare_decimal).is_err());
        let bare_rational = quantity_form(TypeForm::builtin(BuiltinType::Rational, SPAN));
        assert!(resolve_form(&names, &bare_rational).is_err());
        let text = quantity_form(
            TypeForm::builtin(BuiltinType::Text, SPAN)
                .with_bounds(["0", "8", "nfc"].into_iter().map(str::to_owned).collect()),
        );
        assert!(resolve_form(&names, &text).is_err());
        let record = quantity_form(TypeForm::name("Record", SPAN));
        assert!(resolve_form(&names, &record).is_err());
        let inverted = quantity_form(
            TypeForm::builtin(BuiltinType::Int, SPAN)
                .with_bounds(vec!["2".to_owned(), "-2".to_owned()]),
        );
        assert!(matches!(
            resolve_form(&names, &inverted)
                .expect_err("an inverted interval refuses")
                .fault,
            TypeFormFault::EmptyInterval
        ));
        let reversed_scale = quantity_form(
            TypeForm::builtin(BuiltinType::Decimal, SPAN).with_bounds(
                ["0", "1", "4", "2", "exact"]
                    .into_iter()
                    .map(str::to_owned)
                    .collect(),
            ),
        );
        assert!(matches!(
            resolve_form(&names, &reversed_scale)
                .expect_err("a reversed scale interval refuses")
                .fault,
            TypeFormFault::MalformedDecimal
        ));
    }

    /// FSpec FR-149-AC-27: `Rational[-3, 7; 1, 12]` is well formed and its
    /// membership reads the reduced numerator and denominator; each
    /// malformed bound pair refuses `ill_typed` at the type, bare and as the
    /// carrier of `Quantity<m, C>`.
    #[trace("FSpec-TC-981", "FSpec-FR-149-AC-27")]
    #[test]
    fn a_rational_type_is_well_formed_exactly_when_its_bounds_are_ordered_and_positive() {
        let rational = |bounds: &[&str]| builtin(BuiltinType::Rational, bounds);
        let ValueType::Rational(ref domain) =
            resolve(&rational(&["-3", "7", "1", "12"])).expect("the type is well formed")
        else {
            panic!("a rational type");
        };
        let value = |numerator: i64, denominator: i64| {
            crate::check::test_exact::rational_of(numerator, denominator)
        };
        for (numerator, denominator) in [(1, 4), (-3, 1), (0, 1), (7, 12)] {
            assert!(
                crate::check::test_exact::exact()
                    .contains_rational(domain, &value(numerator, denominator))
                    .expect("within the fixture limits"),
                "{numerator}/{denominator} is a member"
            );
        }
        for (numerator, denominator) in [(8, 1), (-4, 1), (1, 13), (127, 5000)] {
            assert!(
                !crate::check::test_exact::exact()
                    .contains_rational(domain, &value(numerator, denominator))
                    .expect("within the fixture limits"),
                "{numerator}/{denominator} is not a member"
            );
        }

        let names = OneUnit::new(UnitId::Declared(
            crate::check::test_exact::node_key_of(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".to_owned())],
                1,
            )
            .expect("a fixture node key is well formed"),
        ));
        for bounds in [
            ["8", "7", "1", "12"],
            ["0", "1", "0", "12"],
            ["0", "1", "-1", "12"],
            ["0", "1", "13", "12"],
        ] {
            assert_mismatch(&rational(&bounds));
            let refusal = resolve_form(&names, &quantity_form(rational(&bounds)))
                .expect_err("a malformed carrier refuses")
                .into_refusal(&root_location());
            assert!(
                matches!(
                    refusal.cause.as_ref(),
                    CheckCause::IllTyped(IllTypedCause::TypeMismatch)
                ),
                "Quantity<m, Rational{bounds:?}> refused with {:?}",
                refusal.cause
            );
        }
    }

    /// Inverted, missing and non-numeric bounds are refused as a type
    /// mismatch, per builtin.
    #[test]
    fn malformed_bounds_are_refused() {
        assert_mismatch(&builtin(BuiltinType::Int, &["9", "0"]));
        assert_mismatch(&builtin(BuiltinType::Int, &["0"]));
        assert_mismatch(&builtin(BuiltinType::Int, &["zero", "9"]));
        assert_mismatch(&builtin(BuiltinType::Rational, &["0", "1", "0", "5"]));
        assert_mismatch(&builtin(BuiltinType::Decimal, &["0", "9", "3", "1"]));
        assert_mismatch(&builtin(BuiltinType::Text, &["5", "1", "nfc"]));
        assert_mismatch(&builtin(BuiltinType::Text, &["-1", "5"]));
        assert_mismatch(
            &TypeForm::new(TypeFormHead::Population, SPAN)
                .with_bounds(vec!["1".to_owned(), "2".to_owned()]),
        );
    }

    /// FR-333-AC-1: an absent collection bound resolves to `bound: None` for
    /// every kind, and a present bound is a different type; `[3, 2]` refuses
    /// `type-mismatch` at the form's span.
    #[trace("TC-843", "FR-333-AC-1", "FR-333-AC-3")]
    #[test]
    fn an_absent_collection_bound_resolves_to_none() {
        let collection = |kind: CollectionKind, bounds: &[&str]| {
            TypeForm::collection(kind, SPAN)
                .with_arguments(vec![TypeForm::builtin(BuiltinType::Int, SPAN)
                    .with_bounds(vec!["0".to_owned(), "9".to_owned()])])
                .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
        };
        for kind in [
            CollectionKind::Sequence,
            CollectionKind::Set,
            CollectionKind::Bag,
            CollectionKind::OrderedSet,
        ] {
            let resolved =
                resolve(&collection(kind, &[])).expect("an unbounded collection resolves");
            let ValueType::Collection(ref unbounded) = resolved else {
                panic!("a collection type");
            };
            assert_eq!(unbounded.kind(), kind);
            assert_eq!(unbounded.bound(), None);
        }
        let unbounded = resolve(&collection(CollectionKind::Set, &[])).unwrap();
        let bounded = resolve(&collection(CollectionKind::Set, &["0", "8"])).unwrap();
        let ValueType::Collection(ref inner) = bounded else {
            panic!("a collection type");
        };
        assert_eq!(
            inner.bound(),
            Some(CardinalityBound::new(0, 8).expect("a nonempty bound"))
        );
        assert_ne!(unbounded, bounded);
        let inverted = resolve_form(
            &empty_scope().in_source(None, crate::check::test_exact::exact()),
            &collection(CollectionKind::Set, &["3", "2"]),
        )
        .expect_err("an inverted bound refuses");
        assert_eq!(inverted.fault, TypeFormFault::EmptyCardinality);
        assert_eq!(inverted.span, SPAN);
        let refusal = resolve(&collection(CollectionKind::Set, &["3", "2"]))
            .expect_err("an inverted bound refuses");
        assert!(matches!(
            refusal.cause.as_ref(),
            CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
        ));
    }

    /// FR-333-AC-2: `Population<T>` resolves to `Population(None)` and
    /// `Population<T>[4]` to `Population(Some(4))`.
    #[trace("TC-843", "FR-333-AC-2")]
    #[test]
    fn an_absent_population_maximum_resolves_to_none() {
        let population = |bounds: &[&str]| {
            TypeForm::new(TypeFormHead::Population, SPAN)
                .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
        };
        assert_eq!(
            resolve(&population(&[])).expect("an unbounded population resolves"),
            ValueType::Population(None)
        );
        assert_eq!(
            resolve(&population(&["4"])).expect("a bounded population resolves"),
            ValueType::Population(Some(4))
        );
    }

    /// `Option`, a collection and `Reference` each take exactly one type
    /// argument; a collection also needs two cardinality bounds in order.
    #[test]
    fn argument_counts_and_cardinality_bounds_are_checked() {
        let integer = || TypeForm::builtin(BuiltinType::Integer, SPAN);
        assert_mismatch(&TypeForm::builtin(BuiltinType::Option, SPAN));
        assert_mismatch(
            &TypeForm::builtin(BuiltinType::Option, SPAN)
                .with_arguments(vec![integer(), integer()]),
        );
        let sequence = |arguments: Vec<TypeForm>, bounds: &[&str]| {
            TypeForm::collection(CollectionKind::Sequence, SPAN)
                .with_arguments(arguments)
                .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
        };
        assert_mismatch(&sequence(Vec::new(), &["0", "3"]));
        assert_mismatch(&sequence(vec![integer()], &["0"]));
        assert_mismatch(&sequence(vec![integer()], &["3", "1"]));
        assert!(resolve(&sequence(vec![integer()], &["0", "3"])).is_ok());
        assert_mismatch(&TypeForm::builtin(BuiltinType::Reference, SPAN));
        assert_mismatch(
            &TypeForm::builtin(BuiltinType::Reference, SPAN).with_arguments(vec![integer()]),
        );
    }

    /// `Reference<T>` names a declared object type; an undeclared one is a
    /// missing name.
    #[test]
    fn a_reference_to_an_undeclared_object_type_is_a_missing_name() {
        let reference = |name: &str| {
            TypeForm::builtin(BuiltinType::Reference, SPAN)
                .with_arguments(vec![TypeForm::name(name, SPAN)])
        };
        let scope = scope_with(object_type("M::A"), Vec::new());
        assert_eq!(
            resolve_in(&scope, &reference("M::A")).expect("M::A is declared"),
            ValueType::Reference(crate::check::test_exact::effective_id(
                None, "fixture", "o7"
            ))
        );
        let refusal = resolve_in(&scope, &reference("M::B")).unwrap_err();
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::MissingQualifiedName(name) if name.name == "M::B")
        );
    }

    /// A name bound by both an alias and an object type is ambiguous; a
    /// name bound by nothing is missing.
    #[test]
    fn names_resolve_uniquely_or_are_refused() {
        let scope = scope_with(object_type("X"), vec![("X".to_owned(), ValueType::Boolean)]);
        let refusal = resolve_in(&scope, &TypeForm::name("X", SPAN)).unwrap_err();
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::AmbiguousName { name, .. } if name == "X")
        );
        let refusal = resolve(&TypeForm::name("Y", SPAN)).unwrap_err();
        assert!(matches!(refusal.cause.as_ref(), CheckCause::MissingName(name) if name == "Y"));
    }

    /// `Population<T>[N]` has its own head, so a user type named
    /// `Population` resolves as that user type, not as a population.
    #[test]
    fn a_user_type_named_population_is_not_shadowed() {
        let scope = scope_with(
            TypeEnvironment::default(),
            vec![("Population".to_owned(), ValueType::Boolean)],
        );
        assert_eq!(
            resolve_in(&scope, &TypeForm::name("Population", SPAN)).expect("the alias resolves"),
            ValueType::Boolean
        );
        assert_eq!(
            resolve_in(
                &scope,
                &TypeForm::new(TypeFormHead::Population, SPAN).with_bounds(vec!["3".to_owned()])
            )
            .expect("a population type resolves"),
            ValueType::Population(Some(3))
        );
    }
}

#[cfg(test)]
mod stack_safe_type_form_carried_tests {
    use super::*;
    use crate::small_stack::on_small_stack;
    use ix_trace_rs::trace;

    const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

    /// Names one unit, `m`, built under roomy fixture bounds.
    struct OneUnit {
        unit: UnitId,
        exec: crate::check::stage_exec::StageExec,
    }

    impl OneUnit {
        fn new(unit: UnitId) -> Self {
            Self {
                unit,
                exec: crate::check::stage_exec::StageExec::roomy(),
            }
        }
    }

    impl TypeNames for OneUnit {
        fn exact(&self) -> Exact<'_> {
            Exact::new(self.exec.bounds(), self.exec.storage())
        }

        fn named_types(&self, _name: &str) -> &[ValueType] {
            &[]
        }

        fn object_type_named(&self, _name: &str) -> Option<EffectiveId> {
            None
        }

        fn unit_named(&self, name: &str) -> Option<UnitId> {
            (name == "m").then(|| self.unit.clone())
        }
    }

    fn metre() -> UnitId {
        UnitId::Declared(
            crate::check::test_exact::node_key_of(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".to_owned())],
                1,
            )
            .expect("a fixture node key is well formed"),
        )
    }

    /// The old `carried_quantity_type`, which read a `Decimal` or `Rational`
    /// carrier back through `resolve_builtin` (the call cycle QSL-3864 breaks).
    fn carried_quantity_type_recursive(
        names: &impl TypeNames,
        unit: UnitId,
        form: &TypeForm,
    ) -> Result<CarriedQuantityType, TypeFormError> {
        let carrier = match &form.head {
            TypeFormHead::Builtin(BuiltinType::Int) if form.arguments.is_empty() => {
                if !matches!(form.bounds.len(), 2 | 3) {
                    return Err(malformed(form));
                }
                let domain = int_interval(form, names.exact())?;
                let rounding = match form.bounds.get(2) {
                    Some(text) => parse_rounding_mode(text).ok_or_else(|| malformed(form))?,
                    None => RoundingMode::Exact,
                };
                QuantityCarrier::Integer { domain, rounding }
            }
            TypeFormHead::Builtin(BuiltinType::Decimal) if form.arguments.is_empty() => {
                optional_bounds(form, 5)?;
                let decimal = match resolve_builtin(names, BuiltinType::Decimal, form)? {
                    Step::Leaf(value) => match &value {
                        ValueType::Decimal(decimal) => decimal
                            .checked_copy(names.exact().bounds(), names.exact().storage())
                            .map_err(|halt| stopped(form, halt))?,
                        _ => return Err(malformed(form)),
                    },
                    Step::Option { .. } | Step::Collection { .. } | Step::Map { .. } => {
                        return Err(malformed(form));
                    }
                };
                QuantityCarrier::Decimal(decimal)
            }
            TypeFormHead::Builtin(BuiltinType::Rational) if form.arguments.is_empty() => {
                optional_bounds(form, 4)?;
                let domain = match resolve_builtin(names, BuiltinType::Rational, form)? {
                    Step::Leaf(value) => match &value {
                        ValueType::Rational(domain) => domain
                            .checked_copy(names.exact().bounds(), names.exact().storage())
                            .map_err(|halt| stopped(form, halt))?,
                        _ => return Err(malformed(form)),
                    },
                    Step::Option { .. } | Step::Collection { .. } | Step::Map { .. } => {
                        return Err(malformed(form));
                    }
                };
                QuantityCarrier::Rational(domain)
            }
            _ => return Err(malformed(form)),
        };
        Ok(CarriedQuantityType::new(unit, carrier))
    }

    fn carrier(head: BuiltinType, bounds: &[&str]) -> TypeForm {
        TypeForm::builtin(head, SPAN)
            .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
    }

    /// Every bound list of up to five of a few spellings, for each carrier
    /// head, plus carriers with arguments and non-numeric heads.
    fn carriers() -> Vec<TypeForm> {
        let words = ["0", "3", "-2", "exact", "x"];
        let mut lists: Vec<Vec<&str>> = vec![Vec::new()];
        let mut frontier = lists.clone();
        for _ in 0..5 {
            frontier = frontier
                .iter()
                .flat_map(|list| {
                    words.iter().map(move |word| {
                        let mut longer = list.clone();
                        longer.push(word);
                        longer
                    })
                })
                .collect();
            lists.extend(frontier.clone());
        }
        let mut forms = Vec::new();
        for list in &lists {
            for head in [
                BuiltinType::Int,
                BuiltinType::Decimal,
                BuiltinType::Rational,
                BuiltinType::Integer,
            ] {
                forms.push(carrier(head, list));
            }
        }
        forms.push(
            TypeForm::builtin(BuiltinType::Decimal, SPAN)
                .with_arguments(vec![carrier(BuiltinType::Integer, &[])]),
        );
        forms.push(TypeForm::name("m", SPAN));
        forms
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_type_form_carried_matches_recursive() {
        let names = OneUnit::new(metre());
        let (mut accepted, mut refused) = (0, 0);
        for form in carriers() {
            let new = format!("{:?}", carried_quantity_type(metre(), &form, names.exact()));
            let old = format!(
                "{:?}",
                carried_quantity_type_recursive(&names, metre(), &form)
            );
            assert_eq!(new, old, "{form:?}");
            if new.starts_with("Ok") {
                accepted += 1;
            } else {
                refused += 1;
            }
        }
        // Int, Decimal and Rational carriers each resolve for some bounds.
        assert!(accepted >= 3 && refused > accepted, "{accepted} {refused}");
    }

    /// A 100,000-deep `Option` of a `Quantity` with a `Decimal` carrier
    /// resolves on 512 KiB. The call cycle `resolve_builtin` <->
    /// `carried_quantity_type` is bounded at depth 2 (the carrier is a builtin
    /// head), so this test cannot fail on the parent commit: it states that
    /// the whole route is stack safe, and the cycle is removed for the gate.
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_type_form_carried_deep() {
        on_small_stack(|| {
            let names = OneUnit::new(metre());
            let quantity = TypeForm::builtin(BuiltinType::Quantity, SPAN).with_arguments(vec![
                TypeForm::name("m", SPAN),
                carrier(BuiltinType::Decimal, &["0", "1", "0", "4", "nearest-even"]),
            ]);
            let form = (0..100_000).fold(quantity, |inner, _| {
                TypeForm::builtin(BuiltinType::Option, SPAN).with_arguments(vec![inner])
            });
            let resolved = resolve_form(&names, &form).expect("the form resolves");
            let mut nodes = 1;
            let mut held = &resolved;
            while let ValueType::Option(option) = held {
                held = option.payload();
                nodes += 1;
            }
            assert_eq!(nodes, 100_001);
            assert!(matches!(held, ValueType::CarriedQuantity(_)));
        });
    }
}
