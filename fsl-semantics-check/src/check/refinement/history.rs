// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-138 "S3": the check of a refinement's `history` rows.
//!
//! A history row adds one field to every object of a concrete object type,
//! for the refinement only: it has a bounded declared type, an initial
//! literal and at most one update per concrete operation of that type. The
//! checker resolves the type and each operation, rejects a name the type
//! already declares, decides the literal against the declared type's value
//! set statically, and types each update against the declared type with
//! `self` bound to the step's receiver. The field enters the typer's scope
//! as a [`ScopedHistory`], so a field row, a step-row argument or an update
//! reads it; no concrete clause is checked with that scope, so none can.

use std::collections::BTreeMap;

use filament_exact::{
    admit_text, Decimal, EffectiveId, EnumMember, IllTypedCause, OptionValue, Rational, Stop,
    TextPayload, Value, ValueType,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::{
    ExactNumberKind, HistoryLiteralForm, HistoryRowForm, NameForm, RefinementForm,
    RefinementRowForm, TypeForm, TypeFormHead,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{copy_parameters, Checker, RefinementCause, RowContext, RowDraft};
use crate::check::check::ScopedHistory;
use crate::check::exact_ops::{completed, Exact};
use crate::check::refusal::CheckCause;
use crate::check::state_clause::ClauseDeclarations;
use crate::check::type_form::resolve_type_form;
use crate::family::CheckContext;
use filament_checked::key::DeclarationKey;

/// One concrete operation's update of a history field, resolved.
#[derive(Debug)]
pub(crate) struct HistoryUpdateDraft {
    /// The concrete operation.
    pub operation: DeclarationKey,
    /// The new value over the step: `self` is the receiver, then the
    /// operation's parameters.
    pub expression: RowDraft,
}

/// `history C::T.field : Type = initial { on C::T::op : e; ... }`, resolved
/// (FR-138 `HistoryRowDraft`).
#[derive(Debug)]
pub(crate) struct HistoryRowDraft {
    /// The concrete object type the field is added to.
    pub object_type: DeclarationKey,
    /// The field's name.
    pub field: String,
    /// The field's declared type.
    pub declared: ValueType,
    /// The value every object starts with, and an object a step creates
    /// takes.
    pub initial: Value,
    /// The updates, in source order.
    pub updates: Vec<HistoryUpdateDraft>,
}

/// A history row whose type, name and initial literal checked.
pub(super) struct Header<'f> {
    form: &'f HistoryRowForm,
    object: EffectiveId,
    object_name: String,
    object_key: DeclarationKey,
    declared: ValueType,
    initial: Value,
}

/// Whether `declared` has a finite domain a history literal can name
/// (FR-138 "S3": a bounded value type).
/// Whether the type can be the bounded carrier of a history field (FR-138).
#[implements("FR-138-AC-2", "FR-138-AC-9")]
pub fn history_value_type_is_bounded(declared: &ValueType) -> bool {
    let mut current = declared;
    loop {
        match current {
            ValueType::Boolean
            | ValueType::Int(_)
            | ValueType::Text(_)
            | ValueType::Rational(_)
            | ValueType::Enum(_)
            | ValueType::Decimal(_) => return true,
            ValueType::Option(payload) => current = payload,
            ValueType::Integer
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::String
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Composite(_)
            | ValueType::Collection(_)
            | ValueType::Map(_)
            | ValueType::Reference(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => return false,
        }
    }
}

/// The qualified name an enum-typed row is written with, through `Option`.
fn enum_name(written: &TypeForm) -> Option<&NameForm> {
    let mut current = written;
    loop {
        match &current.head {
            TypeFormHead::Name(name) => return Some(name),
            _ => current = current.arguments.first()?,
        }
    }
}

fn mismatch() -> RefinementCause {
    RefinementCause::Check(CheckCause::IllTyped(IllTypedCause::TypeMismatch))
}

/// Why a history literal is no value of its declared type.
#[derive(Debug)]
pub(super) enum LiteralRefused {
    /// The refusal that says why the literal is not one.
    Refused(RefinementCause),
    /// The kernel stop of building the value.
    Stopped(Stop),
}

impl From<RefinementCause> for LiteralRefused {
    fn from(cause: RefinementCause) -> Self {
        Self::Refused(cause)
    }
}

impl From<Stop> for LiteralRefused {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A kernel stop of building a literal value: a semantic stop is the
/// literal's mismatch with its type, any other stop is the stop.
fn literal_stop(stop: Stop) -> LiteralRefused {
    match stop {
        Stop::Semantic(_) => LiteralRefused::Refused(mismatch()),
        stop => LiteralRefused::Stopped(stop),
    }
}

impl<'c, 'a> Checker<'c, 'a> {
    /// The history rows of `form` whose type, name and initial literal
    /// check. Their fields are in the typer's scope from here on, so every
    /// row and update is typed with every field in view.
    pub(super) fn history_headers(
        &mut self,
        form: &'c RefinementForm,
    ) -> Result<Vec<Header<'c>>, Stop> {
        let types = self.types();
        let concrete_types = {
            let found = self.concrete_side.object_types(types);
            self.or_fault(found)
        };
        // The history fields declared so far, by object type and name.
        let mut seen: Vec<(EffectiveId, &str, Span)> = Vec::new();
        let mut headers = Vec::new();
        for row in &form.rows {
            let RefinementRowForm::History(row) = row else {
                continue;
            };
            let Some(object) = concrete_types
                .iter()
                .find(|object| object.name == row.object.name)
            else {
                self.findings
                    .unresolved(&row.object.name, row.object.span, None);
                continue;
            };
            let name = row.field.name.as_str();
            let (bounds, storage) = (&self.bounds, &self.storage);
            // The type, its ancestors and every subtype declare the name: a
            // history field would shadow a subtype's own field in a row.
            let mut declared_by_type = false;
            for other in &concrete_types {
                if types.conforms(&other.id, &object.id, bounds, storage)?
                    && types.attribute(other.id.clone(), name).is_some()
                {
                    declared_by_type = true;
                    break;
                }
            }
            // A field of a type and a field of its ancestor or subtype with one
            // name would be one name on the subtype's objects.
            let mut earlier = None;
            for (other, other_name, span) in &seen {
                if *other_name == name
                    && (types.conforms(other, &object.id, bounds, storage)?
                        || types.conforms(&object.id, other, bounds, storage)?)
                {
                    earlier = Some(*span);
                    break;
                }
            }
            if declared_by_type || earlier.is_some() {
                self.findings.refuse(
                    row.field.span,
                    RefinementCause::Conflicting {
                        name: format!("{}.{name}", object.name),
                        first: earlier.unwrap_or(row.field.span),
                    },
                );
                continue;
            }
            seen.push((object.id.clone(), name, row.field.span));
            let location = Location::root(Origin::Expression);
            let declared = match resolve_type_form(
                &self
                    .declarations
                    .scope
                    .for_declaration(&form.name.name, self.exact()),
                &row.ty,
                &location,
            ) {
                Ok(declared) => declared,
                Err(refusal) => match *refusal.cause {
                    CheckCause::Stopped(stop) => return Err(stop),
                    cause => {
                        self.findings
                            .refuse(row.ty.span, RefinementCause::Check(cause));
                        continue;
                    }
                },
            };
            if !history_value_type_is_bounded(&declared) {
                self.findings.refuse(row.ty.span, mismatch());
                continue;
            }
            let exact = self.exact();
            let initial = match Self::literal(&row.initial, &declared, Some(&row.ty), exact) {
                Ok(initial) => initial,
                Err(LiteralRefused::Refused(cause)) => {
                    self.findings.refuse(row.initial_span, cause);
                    continue;
                }
                Err(LiteralRefused::Stopped(stop)) => return Err(stop),
            };
            if !declared.admits(&initial, exact.bounds(), exact.storage())? {
                self.findings.refuse(row.initial_span, mismatch());
                continue;
            }
            self.history.push(ScopedHistory {
                object_type: object.id.clone(),
                name: name.to_owned(),
                value_type: declared.checked_copy(exact.bounds(), exact.storage())?,
            });
            headers.push(Header {
                form: row,
                object: object.id.clone(),
                object_name: object.name.clone(),
                object_key: object.key.clone(),
                declared,
                initial,
            });
        }
        Ok(headers)
    }

    /// `literal` as a value of `declared`, built under `exact`, or the
    /// refusal that says why it is not one (FSpec FR-375's history-literal
    /// rule). Whether the value is a member of the declared type's value set
    /// is the caller's check.
    pub(super) fn literal(
        literal: &HistoryLiteralForm,
        declared: &ValueType,
        written: Option<&TypeForm>,
        exact: Exact<'_>,
    ) -> Result<Value, LiteralRefused> {
        let (bounds, storage) = (exact.bounds(), exact.storage());
        // Each `Option` level descends into its payload (FR-356 Behavior 5:
        // no native recursion per level), and the present values are built on
        // the way back up, innermost first.
        let mut payloads: Vec<&ValueType> = Vec::new();
        let mut declared = declared;
        let mut written = written;
        let base = loop {
            let step = match (literal, declared) {
                (HistoryLiteralForm::Exact(number), ValueType::Decimal(_))
                    if number.kind == ExactNumberKind::Decimal =>
                {
                    let scale = number
                        .second
                        .to_u64()
                        .and_then(|scale| u32::try_from(scale).ok())
                        .ok_or_else(mismatch)?;
                    let coefficient = number.first.to_integer(bounds, storage)?;
                    Ok(Value::Decimal(Decimal::from_coefficient(
                        coefficient,
                        scale,
                        bounds,
                        storage,
                    )?))
                }
                (HistoryLiteralForm::EnumMember(name), ValueType::Enum(shape)) => {
                    let (case, owner) = name.segments.split_last().ok_or_else(mismatch)?;
                    let named = written
                        .and_then(enum_name)
                        .and_then(|written| written.segments.last());
                    if owner.last() != named {
                        return Err(mismatch().into());
                    }
                    let variant = shape
                        .variants()
                        .find(|variant| variant.case() == case)
                        .ok_or_else(mismatch)?;
                    let rank = shape
                        .checked_rank(variant, bounds, storage)?
                        .ok_or_else(mismatch)?;
                    Ok(Value::Enum(EnumMember::construct(
                        variant.clone(),
                        rank,
                        bounds,
                        storage,
                    )?))
                }
                (HistoryLiteralForm::Integer(integer), ValueType::Int(_)) => {
                    Ok(Value::Integer(integer.to_integer(bounds, storage)?))
                }
                (HistoryLiteralForm::Boolean(value), ValueType::Boolean) => {
                    Ok(Value::Boolean(*value))
                }
                (HistoryLiteralForm::None, ValueType::Option(payload)) => {
                    let payload_type = payload.payload().checked_copy(bounds, storage)?;
                    completed(OptionValue::construct(payload_type, None, bounds, storage))
                        .map_err(literal_stop)
                }
                (HistoryLiteralForm::Text(text), ValueType::Text(text_type)) => {
                    let payload = TextPayload::construct(
                        text.text(),
                        Some(text.spelling()),
                        bounds,
                        storage,
                    )?;
                    completed(admit_text(&payload, text_type, bounds, storage))
                        .map(Value::Text)
                        .map_err(literal_stop)
                }
                (HistoryLiteralForm::Exact(number), ValueType::Rational(_))
                    if number.kind == ExactNumberKind::Rational =>
                {
                    let numerator = number.first.to_integer(bounds, storage)?;
                    let denominator = number.second.to_integer(bounds, storage)?;
                    Rational::from_parts(&numerator, &denominator, bounds, storage)
                        .map(Value::Rational)
                        .map_err(literal_stop)
                }
                (_, ValueType::Option(payload)) => {
                    payloads.push(payload);
                    declared = payload;
                    written = written.and_then(|written| written.arguments.first());
                    continue;
                }
                _ => Err(mismatch().into()),
            };
            break step;
        };
        let mut value = base?;
        for payload in payloads.into_iter().rev() {
            let payload_type = payload.checked_copy(bounds, storage)?;
            value = completed(OptionValue::construct(
                payload_type,
                Some(value),
                bounds,
                storage,
            ))
            .map_err(literal_stop)?;
        }
        Ok(value)
    }

    /// The history rows of `headers`, each with its updates checked.
    pub(super) fn history_rows(
        &mut self,
        headers: Vec<Header<'c>>,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Result<Vec<HistoryRowDraft>, Stop> {
        let types = self.types();
        let concrete_types = {
            let found = self.concrete_side.object_types(types);
            self.or_fault(found)
        };
        let mut rows = Vec::new();
        for header in headers {
            let mut firsts: BTreeMap<String, Span> = BTreeMap::new();
            let mut updates = Vec::new();
            let mut complete = true;
            for update in &header.form.updates {
                let Some((object, declaring, concrete)) =
                    self.operation_named(&update.operation, &concrete_types, None)?
                else {
                    complete = false;
                    continue;
                };
                if object.id != header.object {
                    // An operation of another type is no operation of this
                    // row's type.
                    self.findings
                        .malformed(&update.operation.name, update.operation.span);
                    complete = false;
                    continue;
                }
                if let Some(first) = firsts.get(concrete.name()) {
                    self.findings.refuse(
                        update.span,
                        RefinementCause::Conflicting {
                            name: format!("{}::{}", header.object_name, concrete.name()),
                            first: *first,
                        },
                    );
                    complete = false;
                    continue;
                }
                firsts.insert(concrete.name().to_owned(), update.span);
                let key = self.concrete_side.model.operation_key(
                    &filament_checked::construct::clause_operation(
                        declaring,
                        crate::check::declaration_copy::operation(
                            concrete,
                            &self.bounds,
                            &self.storage,
                        )?,
                    ),
                );
                let Some(key) = key.cloned() else {
                    self.fault("concrete-operation-has-a-declaration-key");
                    complete = false;
                    continue;
                };
                let mut parameters =
                    vec![("self".to_owned(), ValueType::Reference(object.id.clone()))];
                parameters.extend(copy_parameters(concrete.parameters(), self.exact())?);
                let expression = self.check_row(
                    &update.value,
                    &header.declared,
                    RowContext {
                        parameters,
                        kind: filament_semantic_value::temporal::StateClauseKind::Postcondition,
                        operation: Some(concrete.name().to_owned()),
                        label: format!("{}.{}", header.object_name, header.form.field.name),
                        range_agnostic: true,
                    },
                    cx,
                );
                match expression {
                    Some(expression) => updates.push(HistoryUpdateDraft {
                        operation: key,
                        expression,
                    }),
                    None => complete = false,
                }
            }
            if complete {
                rows.push(HistoryRowDraft {
                    object_type: header.object_key,
                    field: header.form.field.name.clone(),
                    declared: header.declared,
                    initial: header.initial,
                    updates,
                });
            }
        }
        Ok(rows)
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::{TextProfile, TextProvenance, TextType};
    use fsl_forms::StringLiteral;
    use ix_trace_rs::trace;

    use super::*;

    /// The spelling the provenance of the history `Text` literal written
    /// `spelling` keeps.
    fn provenance(spelling: &str, text_type: TextType) -> String {
        let literal = StringLiteral::from_spelling(spelling).expect("a quoted text");
        let value = Checker::literal(
            &HistoryLiteralForm::Text(literal),
            &ValueType::Text(text_type),
            None,
            crate::check::test_exact::exact(),
        )
        .expect("the literal is a value of its Text type");
        let Value::Text(text) = value else {
            panic!("a Text value, not {value:?}");
        };
        let TextProvenance::SourceLiteral(kept) = text.payload().provenance() else {
            panic!("a source literal keeps its spelling");
        };
        kept.to_string()
    }

    /// FR-310-AC-4, FSpec TC-186 T06b: a history row's `Text` initial keeps
    /// its quoted spelling as provenance, so a raw `é` and `\u00e9` stay
    /// distinct over one retained value.
    #[trace("FR-310-AC-4", "FSpec-TC-186", "FSpec-FR-141-AC-4")]
    #[test]
    fn a_history_text_initial_keeps_its_spelling_as_provenance() {
        for profile in [TextProfile::BinaryUtf8, TextProfile::Nfc] {
            let text_type = TextType::new(0, 8, profile).expect("a Text type");
            let raw = provenance("\"\u{e9}\"", text_type);
            let escaped = provenance("\"\\u00e9\"", text_type);
            assert_eq!(raw, "\"\u{e9}\"");
            assert_eq!(escaped, "\"\\u00e9\"");
            assert_ne!(raw, escaped);
            assert_eq!(raw, provenance("\"\u{e9}\"", text_type));
        }
    }
}

#[cfg(test)]
mod stack_safe_history_tests {
    use super::*;
    use crate::small_stack::on_small_stack;
    use filament_exact::Integer;
    use fsl_forms::{BuiltinType, IntegerLiteral};
    use ix_trace_rs::trace;

    /// The old recursive `bounded`.
    fn bounded_recursive(declared: &ValueType) -> bool {
        match declared {
            ValueType::Boolean
            | ValueType::Int(_)
            | ValueType::Text(_)
            | ValueType::Rational(_)
            | ValueType::Enum(_)
            | ValueType::Decimal(_) => true,
            ValueType::Option(payload) => bounded_recursive(payload),
            ValueType::Integer
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::String
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Composite(_)
            | ValueType::Collection(_)
            | ValueType::Map(_)
            | ValueType::Reference(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => false,
        }
    }

    /// The old recursive `Checker::literal`, over the same kernel
    /// constructors.
    fn literal_recursive(
        literal: &HistoryLiteralForm,
        declared: &ValueType,
        written: Option<&TypeForm>,
    ) -> Result<Value, LiteralRefused> {
        let exact = crate::check::test_exact::exact();
        let (bounds, storage) = (exact.bounds(), exact.storage());
        match (literal, declared) {
            (HistoryLiteralForm::Exact(number), ValueType::Decimal(_))
                if number.kind == ExactNumberKind::Decimal =>
            {
                let scale = number
                    .second
                    .to_u64()
                    .and_then(|scale| u32::try_from(scale).ok())
                    .ok_or_else(mismatch)?;
                let coefficient = number.first.to_integer(bounds, storage)?;
                Ok(Value::Decimal(Decimal::from_coefficient(
                    coefficient,
                    scale,
                    bounds,
                    storage,
                )?))
            }
            (HistoryLiteralForm::EnumMember(name), ValueType::Enum(shape)) => {
                let (case, owner) = name.segments.split_last().ok_or_else(mismatch)?;
                let named = written
                    .and_then(enum_name)
                    .and_then(|written| written.segments.last());
                if owner.last() != named {
                    return Err(mismatch().into());
                }
                let variant = shape
                    .variants()
                    .find(|variant| variant.case() == case)
                    .ok_or_else(mismatch)?;
                let rank = shape
                    .checked_rank(variant, bounds, storage)?
                    .ok_or_else(mismatch)?;
                Ok(Value::Enum(EnumMember::construct(
                    variant.clone(),
                    rank,
                    bounds,
                    storage,
                )?))
            }
            (HistoryLiteralForm::Integer(integer), ValueType::Int(_)) => {
                Ok(Value::Integer(integer.to_integer(bounds, storage)?))
            }
            (HistoryLiteralForm::Boolean(value), ValueType::Boolean) => Ok(Value::Boolean(*value)),
            (HistoryLiteralForm::None, ValueType::Option(payload)) => {
                let payload_type = payload.payload().checked_copy(bounds, storage)?;
                completed(OptionValue::construct(payload_type, None, bounds, storage))
                    .map_err(literal_stop)
            }
            (HistoryLiteralForm::Text(text), ValueType::Text(text_type)) => {
                let payload =
                    TextPayload::construct(text.text(), Some(text.spelling()), bounds, storage)?;
                completed(admit_text(&payload, text_type, bounds, storage))
                    .map(Value::Text)
                    .map_err(literal_stop)
            }
            (HistoryLiteralForm::Exact(number), ValueType::Rational(_))
                if number.kind == ExactNumberKind::Rational =>
            {
                let numerator = number.first.to_integer(bounds, storage)?;
                let denominator = number.second.to_integer(bounds, storage)?;
                Rational::from_parts(&numerator, &denominator, bounds, storage)
                    .map(Value::Rational)
                    .map_err(literal_stop)
            }
            (literal, ValueType::Option(payload)) => {
                let inner = literal_recursive(
                    literal,
                    payload,
                    written.and_then(|written| written.arguments.first()),
                )?;
                let payload_type = payload.checked_copy(bounds, storage)?;
                completed(OptionValue::construct(
                    payload_type,
                    Some(inner),
                    bounds,
                    storage,
                ))
                .map_err(literal_stop)
            }
            _ => Err(mismatch().into()),
        }
    }

    fn int() -> ValueType {
        ValueType::Int(
            crate::check::test_exact::exact()
                .interval(Integer::from(0_i64), Integer::from(9_i64))
                .expect("ordered bounds"),
        )
    }

    fn options(leaf: ValueType, layers: usize) -> ValueType {
        (0..layers).fold(leaf, |inner, _| crate::check::test_exact::option_of(inner))
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_history_bounded_matches_recursive() {
        let mut bounded_count = 0;
        for leaf in [
            ValueType::Boolean,
            int(),
            ValueType::Integer,
            ValueType::String,
            ValueType::Uuid,
        ] {
            for layers in 0..8 {
                let declared = options(crate::check::test_exact::copied(&leaf), layers);
                assert_eq!(
                    history_value_type_is_bounded(&declared),
                    bounded_recursive(&declared),
                    "{declared:?}"
                );
                bounded_count += usize::from(history_value_type_is_bounded(&declared));
            }
        }
        assert_eq!(bounded_count, 16);
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_history_bounded_deep() {
        on_small_stack(|| {
            assert!(history_value_type_is_bounded(&options(int(), 100_000)));
            assert!(!history_value_type_is_bounded(&options(
                ValueType::Integer,
                100_000
            )));
        });
    }

    /// The new `literal` equals the old recursive body, refusals included.
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_history_literal_matches_recursive() {
        let literals = [
            HistoryLiteralForm::Boolean(true),
            HistoryLiteralForm::Integer(IntegerLiteral::parse("5").expect("an integer literal")),
            HistoryLiteralForm::None,
        ];
        let (mut accepted, mut refused) = (0, 0);
        for literal in &literals {
            for leaf in [ValueType::Boolean, int(), ValueType::String] {
                for layers in 0..8 {
                    let declared = options(crate::check::test_exact::copied(&leaf), layers);
                    let new = Checker::literal(
                        literal,
                        &declared,
                        None,
                        crate::check::test_exact::exact(),
                    );
                    let old = literal_recursive(literal, &declared, None);
                    assert!(same_literal(&new, &old), "{literal:?} {declared:?}");
                    if new.is_ok() {
                        accepted += 1;
                    } else {
                        refused += 1;
                    }
                }
            }
        }
        assert!(accepted > 8 && refused > 8, "{accepted} {refused}");
        let (more_accepted, more_refused) = exact_text_and_enum_literals_match_recursive();
        assert!(
            more_accepted > 20 && more_refused > 20,
            "{more_accepted} {more_refused}"
        );
    }

    /// Whether two walks read one literal alike: equal values under the
    /// kernel's member equality, or the same refusal. A `Value`'s `Debug`
    /// names only its kind.
    fn same_literal(
        new: &Result<Value, LiteralRefused>,
        old: &Result<Value, LiteralRefused>,
    ) -> bool {
        use crate::check::test_exact::{bounds, storage};
        match (new, old) {
            (Ok(new), Ok(old)) => matches!(
                filament_exact::member_equal(new, old, bounds(), storage()),
                filament_exact::Outcome::Completed(true)
            ),
            (Err(new), Err(old)) => format!("{new:?}") == format!("{old:?}"),
            _ => false,
        }
    }

    /// `written` as an `Option` of `name` in `layers` layers, or no form.
    fn written_form(name: Option<&str>, layers: usize) -> Option<TypeForm> {
        name.map(|name| wrapped(TypeForm::name(name, SPAN), layers))
    }

    /// The arms the Boolean/Integer/None inputs never reach: exact decimal
    /// and rational literals, text, and enum members with the `written` form
    /// handed down one `Option` layer at a time, matched and mismatched.
    fn exact_text_and_enum_literals_match_recursive() -> (usize, usize) {
        use crate::check::test_exact::{bounds, exact, node_key_of, storage};
        use filament_exact::{
            DecimalType, EnumShape, PathSegment, RationalDomain, RoundingMode, TextProfile,
            TextType, VariantId,
        };
        use fsl_forms::{ExactNumberForm, StringLiteral};

        let interval = |low: i64, high: i64| {
            exact()
                .interval(Integer::from(low), Integer::from(high))
                .expect("ordered")
        };
        let declaration =
            node_key_of("p", vec![PathSegment::Text("Colour".to_owned())], 0).expect("a node key");
        let shape = EnumShape::construct(
            false,
            ["Red", "Green"]
                .map(|case| {
                    VariantId::construct(declaration.clone(), case.to_owned(), bounds(), storage())
                        .expect("a case")
                })
                .into(),
            bounds(),
            storage(),
        )
        .expect("an enum shape");
        let number = |kind, first: i64, second: i64| {
            HistoryLiteralForm::Exact(ExactNumberForm {
                kind,
                first: IntegerLiteral::parse(&first.to_string()).expect("an integer literal"),
                second: IntegerLiteral::parse(&second.to_string()).expect("an integer literal"),
                span: SPAN,
            })
        };
        let text = |spelling: &str| {
            HistoryLiteralForm::Text(StringLiteral::from_spelling(spelling).expect("quoted text"))
        };
        let member = |name: &str| HistoryLiteralForm::EnumMember(NameForm::new(name, SPAN));
        let literals = [
            number(ExactNumberKind::Decimal, 5, 2),
            number(ExactNumberKind::Decimal, 5, i64::MAX),
            number(ExactNumberKind::Decimal, 5, -1),
            number(ExactNumberKind::Rational, 1, 2),
            number(ExactNumberKind::Rational, 1, 0),
            text("\"abc\""),
            text("\"far too long a text\""),
            member("Colour::Red"),
            member("Colour::Green"),
            member("Colour::Blue"),
            member("Other::Red"),
            member("Red"),
            HistoryLiteralForm::Boolean(false),
            HistoryLiteralForm::None,
        ];
        let declared_leaves = [
            ValueType::Decimal(
                DecimalType::from_bounds(
                    Integer::from(0_i64),
                    Integer::from(999_i64),
                    0,
                    3,
                    RoundingMode::default(),
                    bounds(),
                    storage(),
                )
                .expect("within the fixture limits")
                .expect("a decimal type"),
            ),
            ValueType::Rational(
                RationalDomain::construct(interval(0, 9), interval(1, 4), bounds(), storage())
                    .expect("a rational domain"),
            ),
            ValueType::Text(TextType::new(0, 8, TextProfile::UnicodeScalars).expect("a text type")),
            ValueType::Enum(shape),
            ValueType::Boolean,
        ];
        let writtens = [None, Some("Colour"), Some("Other")];
        let (mut accepted, mut refused) = (0, 0);
        for literal in &literals {
            for leaf in &declared_leaves {
                for layers in 0..4 {
                    let declared = options(crate::check::test_exact::copied(leaf), layers);
                    for name in writtens {
                        // The form has as many layers as the type, one
                        // fewer, or none, so the hand-down runs out too.
                        for written_layers in [layers, layers.saturating_sub(1), 0] {
                            let written = written_form(name, written_layers);
                            let new =
                                Checker::literal(literal, &declared, written.as_ref(), exact());
                            let old = literal_recursive(literal, &declared, written.as_ref());
                            assert!(
                                same_literal(&new, &old),
                                "{literal:?} {declared:?} {written:?}"
                            );
                            if new.is_ok() {
                                accepted += 1;
                            } else {
                                refused += 1;
                            }
                        }
                    }
                }
            }
        }
        (accepted, refused)
    }

    /// A 20,000-deep `Option` row literal on 512 KiB. The depth is below
    /// 100,000 because `OptionValue::present` compares the remaining chain at
    /// each layer (quadratic, in `filament-exact`, outside this walk).
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_history_literal_deep() {
        on_small_stack(|| {
            let declared = options(ValueType::Boolean, 20_000);
            let value = Checker::literal(
                &HistoryLiteralForm::Boolean(true),
                &declared,
                None,
                crate::check::test_exact::exact(),
            )
            .expect("the literal is a value of the deep option");
            let mut nodes = 0;
            let mut cursor = &value;
            loop {
                nodes += 1;
                let Value::Option(option) = cursor else {
                    break;
                };
                let Some(inner) = option.payload() else {
                    break;
                };
                cursor = inner;
            }
            assert_eq!(nodes, 20_001);
        });
    }

    /// The old recursive `enum_name`.
    fn enum_name_recursive(written: &TypeForm) -> Option<&NameForm> {
        match &written.head {
            TypeFormHead::Name(name) => Some(name),
            _ => written.arguments.first().and_then(enum_name_recursive),
        }
    }

    const SPAN: Span = Span { start: 0, end: 0 };

    fn wrapped(leaf: TypeForm, layers: usize) -> TypeForm {
        (0..layers).fold(leaf, |inner, _| {
            TypeForm::builtin(BuiltinType::Option, SPAN).with_arguments(vec![inner])
        })
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_enum_name_matches_recursive() {
        let mut named = 0;
        for leaf in [
            TypeForm::name("Colour", SPAN),
            TypeForm::builtin(BuiltinType::Integer, SPAN),
            TypeForm::builtin(BuiltinType::Option, SPAN),
            TypeForm::builtin(BuiltinType::Map, SPAN).with_arguments(vec![
                TypeForm::builtin(BuiltinType::Integer, SPAN),
                TypeForm::name("Second", SPAN),
            ]),
        ] {
            for layers in 0..8 {
                let form = wrapped(leaf.clone(), layers);
                let new = enum_name(&form);
                assert_eq!(
                    format!("{new:?}"),
                    format!("{:?}", enum_name_recursive(&form)),
                    "{form:?}"
                );
                named += usize::from(new.is_some());
            }
        }
        assert_eq!(named, 8);
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_enum_name_deep() {
        on_small_stack(|| {
            let form = wrapped(TypeForm::name("Colour", SPAN), 100_000);
            assert_eq!(
                enum_name(&form).map(|name| name.name.as_str()),
                Some("Colour")
            );
            let none = wrapped(TypeForm::builtin(BuiltinType::Integer, SPAN), 100_000);
            assert!(enum_name(&none).is_none());
        });
    }
}
