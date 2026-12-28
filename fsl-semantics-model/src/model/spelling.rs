// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source names retained for diagnostics, independent of checked identities.

use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    Bounds, CollectionKind, EffectiveId, IeeeWidth, Integer, NodeKey, QuantityCarrier, Rational,
    Stop, StorageBudget, UnitDomain, UnitId, ValueType,
};
use ix_trace_rs::implements;

use super::domain_package::ValueTypeRef;

/// A source object's member position, independent of its displayed name.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum MemberSlot {
    /// A declared field.
    Field(DeclarationKey),
    /// An operation's parameter, in authored order.
    Parameter {
        /// The declaring operation.
        operation: DeclarationKey,
        /// The parameter's position in its declaration.
        position: usize,
    },
    /// An operation's result.
    Result(DeclarationKey),
}

/// One node of a flat alias tree. Child indices keep deep trees off the native stack.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AliasNode {
    /// The alias written at this type position, when retained.
    pub alias: Option<String>,
    /// Indices of child positions in the enclosing alias tree.
    pub children: Vec<usize>,
}

/// The aliases written at each position of one checked member type.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AliasTree {
    /// The flat nodes of this type's alias tree.
    pub nodes: Vec<AliasNode>,
}

/// A checked clock member's FR-789 rendering and outermost-first collection layers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceClockEntry {
    /// The rendered member type, including any optional shape.
    pub member_type: String,
    /// Whether the member itself is optional.
    pub optional: bool,
    /// Each collection layer's kind, minimum and maximum.
    pub collections: Vec<(String, String, String)>,
}

/// The names needed to spell a source model's checked types. These maps are
/// diagnostic context; they do not contribute to model or type identities.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SourceSpellings {
    nodes: BTreeMap<NodeKey, String>,
    objects: BTreeMap<EffectiveId, String>,
    units: BTreeMap<NodeKey, String>,
    aliases: BTreeMap<MemberSlot, AliasTree>,
    clock_results: BTreeMap<DeclarationKey, SourceClockEntry>,
}

impl SourceSpellings {
    /// Record, tuple, union or enum declaration name, if retained.
    pub fn node_name(&self, key: &NodeKey) -> Option<&str> {
        self.nodes.get(key).map(String::as_str)
    }
    /// Object type name, if retained.
    pub fn object_name(&self, key: &EffectiveId) -> Option<&str> {
        self.objects.get(key).map(String::as_str)
    }
    /// Declared unit name, if retained.
    pub fn unit_name(&self, key: &NodeKey) -> Option<&str> {
        self.units.get(key).map(String::as_str)
    }
    /// Set a declaration's diagnostic name without changing its checked key.
    pub fn name_node(&mut self, key: NodeKey, name: String) {
        self.nodes.insert(key, name);
    }
    /// Set an object type's diagnostic name.
    pub fn name_object(&mut self, key: EffectiveId, name: String) {
        self.objects.insert(key, name);
    }
    /// Set a declared unit's diagnostic name.
    pub fn name_unit(&mut self, key: NodeKey, name: String) {
        self.units.insert(key, name);
    }
    /// Retain the tree for `slot` when at least one node names an alias.
    pub fn aliases(&mut self, slot: MemberSlot, tree: AliasTree) {
        if tree.nodes.iter().any(|node| node.alias.is_some()) {
            self.aliases.insert(slot, tree);
        }
    }
    /// Retain the checked clock result of an original operation declaration.
    pub fn add_clock_result(&mut self, operation: DeclarationKey, clock: SourceClockEntry) {
        self.clock_results.insert(operation, clock);
    }

    /// The source-owned clock results, by their exact operation declaration keys.
    pub fn clock_results(&self) -> impl Iterator<Item = (&DeclarationKey, &SourceClockEntry)> {
        self.clock_results.iter()
    }
    /// Name composite or enum owners, or the object type of a reference.
    pub fn name_type(&mut self, value_type: &ValueType, name: &str) {
        match value_type {
            ValueType::Composite(key) => self.name_node(key.clone(), name.to_owned()),
            ValueType::Enum(shape) => {
                for variant in shape.variants() {
                    self.name_node(variant.owner().clone(), name.to_owned());
                }
            }
            ValueType::Reference(key) => self.name_object(key.clone(), name.to_owned()),
            _ => {}
        }
    }
}

/// The FSL spelling of a member type, retaining the aliases of `slot` when
/// supplied. Domain member variants keep their existing identity spelling.
///
/// # Errors
///
/// The kernel [`Stop`] when a part cannot be rendered under `bounds` and
/// `storage`, or the work is cancelled.
pub fn fsl_spelling(
    value_type: &ValueTypeRef,
    spellings: &SourceSpellings,
    slot: Option<&MemberSlot>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    match value_type {
        ValueTypeRef::Resolved(value_type) => render(
            value_type,
            Some(spellings),
            slot.and_then(|slot| spellings.aliases.get(slot)),
            Render { bounds, storage },
        ),
        _ => value_type.identity(bounds, storage),
    }
}

/// The source-facing FSL spelling of one checked value type, using retained
/// selected-model names for nominal declarations and units.
///
/// # Errors
///
/// As [`fsl_spelling`].
#[implements("FSpec-FR-450-AC-8")]
pub fn resolved_fsl_spelling(
    value_type: &ValueType,
    spellings: &SourceSpellings,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    render(
        value_type,
        Some(spellings),
        None,
        Render { bounds, storage },
    )
}

/// A checked type's internal identity text. It is never a user-facing spelling.
pub(crate) fn identity_spelling(
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    Ok(format!(
        "resolved:{}",
        structural_spelling(value_type, bounds, storage)?
    ))
}

/// A checked type's complete structural spelling, for a diagnostic that has
/// no source spellings to name it by: every bound, unit, enum case and
/// reference is written from the type's own parts, never from `Debug`.
///
/// # Errors
/// The kernel stop when the cancel or a bound stops a rendered part.
pub fn structural_spelling(
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    render(value_type, None, None, Render { bounds, storage })
}

/// A borrowed value type or quantity carrier used by spelling traversal.
#[derive(Clone, Copy)]
pub enum TypeView<'a> {
    /// A semantic value type.
    Value(&'a ValueType),
    /// The carrier of a carried quantity.
    Carrier(&'a QuantityCarrier),
}

impl<'a> TypeView<'a> {
    /// Return the direct child views traversed when spelling this shape.
    pub fn children(self) -> Vec<Self> {
        match self {
            Self::Value(ValueType::Option(inner)) => vec![Self::Value(inner)],
            Self::Value(ValueType::Collection(collection)) => {
                vec![Self::Value(collection.element())]
            }
            Self::Value(ValueType::Map(map)) => {
                vec![Self::Value(map.key()), Self::Value(map.values())]
            }
            Self::Value(ValueType::CarriedQuantity(quantity)) => {
                vec![Self::Carrier(quantity.carrier())]
            }
            _ => Vec::new(),
        }
    }
}

/// The bounded renderer of the kernel parts a spelling names: integers and
/// node keys are rendered under the caller's bounds and storage, and each
/// rendered part polls cancellation.
#[derive(Clone, Copy)]
struct Render<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl Render<'_> {
    fn integer(self, value: &Integer) -> Result<String, Stop> {
        Ok(value
            .to_decimal_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }

    fn node(self, key: &NodeKey) -> Result<String, Stop> {
        Ok(key
            .to_identity_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }
}

fn render(
    value_type: &ValueType,
    spellings: Option<&SourceSpellings>,
    aliases: Option<&AliasTree>,
    with: Render<'_>,
) -> Result<String, Stop> {
    enum Part<'a> {
        Type(TypeView<'a>, Option<usize>),
        Text(String),
    }
    let mut parts = vec![Part::Type(TypeView::Value(value_type), aliases.map(|_| 0))];
    let mut output = String::new();
    while let Some(part) = parts.pop() {
        with.bounds.poll()?;
        let (view, alias) = match part {
            Part::Text(text) => {
                output.push_str(&text);
                continue;
            }
            Part::Type(view, alias) => (view, alias),
        };
        let alias = alias.and_then(|index| aliases?.nodes.get(index));
        if let Some(name) = alias.and_then(|node| node.alias.as_deref()) {
            output.push_str(name);
            continue;
        }
        let child = |position| alias.and_then(|node| node.children.get(position)).copied();
        let ty = match view {
            TypeView::Carrier(carrier) => {
                output.push_str(&carrier_spelling(carrier, with)?);
                continue;
            }
            TypeView::Value(value_type) => value_type,
        };
        match ty {
            ValueType::Boolean => output.push_str("Boolean"),
            ValueType::Integer => output.push_str("Integer"),
            ValueType::String => output.push_str("String"),
            ValueType::Uuid => output.push_str("UUID"),
            ValueType::Timestamp => output.push_str("Timestamp"),
            ValueType::Bytes => output.push_str("Bytes"),
            ValueType::JsonObject => output.push_str("JsonObject"),
            ValueType::Int(interval) => output.push_str(&format!(
                "Int[{}, {}]",
                with.integer(interval.lower())?,
                with.integer(interval.upper())?
            )),
            ValueType::Rational(domain) => output.push_str(&rational_spelling(domain, with)?),
            ValueType::Decimal(decimal) => output.push_str(&decimal_spelling(decimal, with)?),
            ValueType::Float(float) => output.push_str(&format!(
                "{}[{}]",
                match float.width() {
                    IeeeWidth::Binary32 => "Float32",
                    IeeeWidth::Binary64 => "Float64",
                },
                float.rounding().as_str()
            )),
            ValueType::Text(text) => output.push_str(&format!(
                "Text[{}, {}; {}]",
                text.min(),
                text.max(),
                match text.profile() {
                    filament_exact::TextProfile::Nfc => "nfc",
                    filament_exact::TextProfile::Nfd => "nfd",
                    filament_exact::TextProfile::Nfkc => "nfkc",
                    filament_exact::TextProfile::Nfkd => "nfkd",
                    filament_exact::TextProfile::UnicodeScalars => "unicode-scalars",
                    filament_exact::TextProfile::BinaryUtf8 => "binary-utf8",
                }
            )),
            ValueType::Composite(key) => output.push_str(&named_node(key, spellings, with)?),
            ValueType::Enum(shape) => {
                let name = shape
                    .variants()
                    .next()
                    .and_then(|variant| spellings?.node_name(variant.owner()));
                if let Some(name) = name {
                    output.push_str(name);
                } else {
                    if spellings.is_some() {
                        output.push_str("resolved:");
                    }
                    output.push_str("Enum<");
                    for (index, variant) in shape.variants().enumerate() {
                        with.bounds.poll()?;
                        if index != 0 {
                            output.push_str(", ");
                        }
                        output.push_str(&with.node(variant.owner())?);
                        output.push_str("::");
                        output.push_str(variant.case());
                    }
                    output.push('>');
                }
            }
            ValueType::Reference(key) => {
                output.push_str("Reference<");
                if let Some(name) = spellings.and_then(|names| names.object_name(key)) {
                    output.push_str(name);
                } else {
                    if spellings.is_some() {
                        output.push_str("resolved:");
                    }
                    output.push_str(&effective_identity(key));
                }
                output.push('>');
            }
            ValueType::ClockReference => output.push_str("Reference<Clock>"),
            ValueType::Quantity(unit) => output.push_str(&format!(
                "Quantity<{}>",
                unit_spelling(unit, spellings, with)?
            )),
            ValueType::CarriedQuantity(quantity) => {
                output.push_str(&format!(
                    "Quantity<{}, ",
                    unit_spelling(quantity.unit(), spellings, with)?
                ));
                parts.push(Part::Text(">".to_owned()));
                parts.push(Part::Type(TypeView::Carrier(quantity.carrier()), child(0)));
            }
            ValueType::BoundedQuantity(quantity) => {
                let unit = unit_spelling(quantity.unit(), spellings, with)?;
                output.push_str(&bounded_quantity_spelling(
                    &unit,
                    quantity.min().map(filament_exact::Quantity::magnitude),
                    quantity.max().map(filament_exact::Quantity::magnitude),
                    with.bounds,
                    with.storage,
                )?);
            }
            ValueType::Option(inner) => {
                output.push_str("Option<");
                parts.push(Part::Text(">".to_owned()));
                parts.push(Part::Type(TypeView::Value(inner), child(0)));
            }
            ValueType::Collection(collection) => {
                output.push_str(match collection.kind() {
                    CollectionKind::Sequence => "Sequence",
                    CollectionKind::Set => "Set",
                    CollectionKind::Bag => "Bag",
                    CollectionKind::OrderedSet => "OrderedSet",
                });
                output.push('<');
                parts.push(Part::Text(format!(">{}", cardinality(collection.bound()))));
                parts.push(Part::Type(TypeView::Value(collection.element()), child(0)));
            }
            ValueType::Map(map) => {
                output.push_str("Map<");
                parts.push(Part::Text(format!(">{}", cardinality(map.bound()))));
                parts.push(Part::Type(TypeView::Value(map.values()), child(1)));
                parts.push(Part::Text(", ".to_owned()));
                parts.push(Part::Type(TypeView::Value(map.key()), child(0)));
            }
            ValueType::Population(maximum) => {
                if spellings.is_some() {
                    output.push_str("resolved:");
                }
                output.push_str("Population");
                if let Some(maximum) = maximum {
                    output.push_str(&format!("[{maximum}]"));
                }
            }
        }
    }
    Ok(output)
}

fn cardinality(bound: Option<filament_exact::CardinalityBound>) -> String {
    bound.map_or_else(String::new, |bound| {
        format!("[{}, {}]", bound.minimum(), bound.maximum())
    })
}

fn named_node(
    key: &NodeKey,
    spellings: Option<&SourceSpellings>,
    with: Render<'_>,
) -> Result<String, Stop> {
    match spellings.and_then(|names| names.node_name(key)) {
        Some(name) => Ok(name.to_owned()),
        None if spellings.is_some() => Ok(format!("resolved:{}", with.node(key)?)),
        None => with.node(key),
    }
}

fn effective_identity(key: &EffectiveId) -> String {
    let declarations: Vec<_> = key
        .owner_chain()
        .iter()
        .map(|key| serde_json::json!({"package": key.package(), "node": key.node()}))
        .collect();
    serde_json::Value::Array(declarations).to_string()
}

fn unit_spelling(
    unit: &UnitId,
    spellings: Option<&SourceSpellings>,
    with: Render<'_>,
) -> Result<String, Stop> {
    unit_spelling_by(
        unit,
        &|key: &NodeKey| match spellings.and_then(|names| names.unit_name(key)) {
            Some(name) => Ok(name.to_owned()),
            None if spellings.is_some() => Ok(format!("resolved:{}", with.node(key)?)),
            None => with.node(key),
        },
        with.bounds,
        with.storage,
    )
}

/// The spelling of `unit`, a declared unit by its name and a compound one by
/// its terms, `name` spelling each unit node: the one unit spelling every
/// type spelling uses.
///
/// # Errors
///
/// The first stop of `name` or of rendering an exponent under `bounds` and
/// `storage`.
pub fn unit_spelling_by(
    unit: &UnitId,
    name: &dyn Fn(&NodeKey) -> Result<String, Stop>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    let with = Render { bounds, storage };
    match unit.domain() {
        UnitDomain::Declared => unit.declared_key().map_or_else(|| Ok(String::new()), name),
        UnitDomain::Compound => {
            let mut terms = Vec::new();
            for (key, exponent) in unit.compound_terms().unwrap_or_default() {
                bounds.poll()?;
                terms.push(format!("{}^{}", name(key)?, with.integer(exponent)?));
            }
            Ok(terms.join("*"))
        }
    }
}

fn decimal_spelling(
    decimal: &filament_exact::DecimalType,
    with: Render<'_>,
) -> Result<String, Stop> {
    Ok(format!(
        "Decimal[{}, {}; {}, {}; {}]",
        with.integer(decimal.lower())?,
        with.integer(decimal.upper())?,
        decimal.min_scale(),
        decimal.max_scale(),
        decimal.rounding().as_str()
    ))
}

fn rational_spelling(
    domain: &filament_exact::RationalDomain,
    with: Render<'_>,
) -> Result<String, Stop> {
    Ok(format!(
        "Rational[{}, {}; {}, {}]",
        with.integer(domain.numerator().lower())?,
        with.integer(domain.numerator().upper())?,
        with.integer(domain.denominator().lower())?,
        with.integer(domain.denominator().upper())?
    ))
}

fn carrier_spelling(carrier: &QuantityCarrier, with: Render<'_>) -> Result<String, Stop> {
    match carrier {
        QuantityCarrier::Decimal(decimal) => decimal_spelling(decimal, with),
        QuantityCarrier::Rational(rational) => rational_spelling(rational, with),
        QuantityCarrier::Integer { domain, rounding } => Ok(format!(
            "Int[{}, {}; {}]",
            with.integer(domain.lower())?,
            with.integer(domain.upper())?,
            rounding.as_str()
        )),
    }
}

/// `Quantity<unit>[min, max]`, each bound a quantity literal in `unit` and `*`
/// for an absent one: the one spelling of a bounded quantity type. A unit
/// with no declared key spells as the empty text, and its bounds as bare
/// magnitudes.
///
/// # Errors
///
/// The kernel [`Stop`] when a magnitude cannot be rendered under `bounds` and
/// `storage`, or the work is cancelled.
pub fn bounded_quantity_spelling(
    unit: &str,
    min: Option<&Rational>,
    max: Option<&Rational>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    let with = Render { bounds, storage };
    let bound = |value: Option<&Rational>| match value {
        None => Ok::<_, Stop>("*".to_owned()),
        Some(value) => Ok(format!("{} {unit}", rational_literal(value, with)?)
            .trim_end()
            .to_owned()),
    };
    Ok(format!(
        "Quantity<{unit}>[{}, {}]",
        bound(min)?,
        bound(max)?
    ))
}

fn rational_literal(value: &Rational, with: Render<'_>) -> Result<String, Stop> {
    if value.denominator() == &Integer::from(1_i64) {
        with.integer(value.numerator())
    } else {
        Ok(format!(
            "rational({}, {})",
            with.integer(value.numerator())?,
            with.integer(value.denominator())?
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::bounded_quantity_spelling;
    use filament_exact::{Cancel, CancelCause, Integer, Rational, Stop};
    use fsl_semantics_value::test_context::context;

    #[test]
    fn bounded_quantity_bounds_render_as_quantity_literals() {
        let (bounds, storage) = context();
        let whole = Rational::from_parts(
            &Integer::from(3_i64),
            &Integer::from(1_i64),
            &bounds,
            &storage,
        )
        .expect("a whole rational");
        let half = Rational::from_parts(
            &Integer::from(-1_i64),
            &Integer::from(2_i64),
            &bounds,
            &storage,
        )
        .expect("a fraction");
        assert_eq!(
            bounded_quantity_spelling("m", Some(&half), Some(&whole), &bounds, &storage),
            Ok("Quantity<m>[rational(-1, 2) m, 3 m]".to_owned())
        );
        assert_eq!(
            bounded_quantity_spelling("", None, Some(&whole), &bounds, &storage),
            Ok("Quantity<>[*, 3]".to_owned())
        );
    }

    #[test]
    fn a_cancelled_spelling_stops_instead_of_rendering() {
        let (bounds, storage) = context();
        let whole = Rational::from_parts(
            &Integer::from(3_i64),
            &Integer::from(1_i64),
            &bounds,
            &storage,
        )
        .expect("a whole rational");
        let cancel = Cancel::new();
        let cancelled = filament_exact::Bounds::new(*bounds.limits(), cancel.clone());
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            bounded_quantity_spelling("m", Some(&whole), None, &cancelled, &storage),
            Err(Stop::Cancelled { .. })
        ));
    }
}
