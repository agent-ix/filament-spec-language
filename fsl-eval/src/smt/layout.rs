// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 Behavior: the state copies. Each field of each universe object is
//! one constant of the field's SMT sort, named `s<i>.<object>.<field>`; an
//! optional field also has a `Bool` presence constant
//! `s<i>.<object>.<field>.present`.

use filament_exact::{Bounds, Integer, Stop, StorageBox, StorageBudget, Value, ValueType};
use std::ops::Not;

use crate::simulation::model::SymbolicSubject;
use crate::smt::exact_model::ExactModelFootprint;
use crate::smt::exact_tuple::{decimal_term, rational_term};
use crate::smt::expression::ExactKind;
use crate::smt::script::{symbol, Script, Sort, Term};
use crate::smt::{Refusal, SmtEncodingRefusal};

/// One state copy: the prefix of the names of its constants, `s<i>`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StateCopy {
    state: String,
    parameters: String,
}

impl StateCopy {
    /// The printed prefix used by this copy's constants.
    pub(crate) fn name(&self) -> &str {
        &self.state
    }

    /// The prefix used by this copy's operation-parameter constants.
    pub(crate) fn parameter_name(&self) -> &str {
        &self.parameters
    }

    /// The copy at `position` of a single subject.
    pub(crate) fn at(position: u64) -> Self {
        let name = format!("s{position}");
        Self {
            state: name.clone(),
            parameters: name,
        }
    }

    /// The copy of trace variable `variable` at joint position `position` of
    /// a hyper query, `s<i>.<t>`.
    pub(crate) fn hyper(position: u64, variable: &str) -> Self {
        let name = format!("s{position}.{variable}");
        Self {
            state: name.clone(),
            parameters: name,
        }
    }

    /// The state at `position` and an independent tuple used only to witness
    /// operation partiality at that state.
    pub(crate) fn failure(position: u64) -> Self {
        Self {
            state: format!("s{position}"),
            parameters: format!("f{position}"),
        }
    }

    /// The hyper state at `position` and an independent tuple for a partial
    /// operation failure at that state.
    pub(crate) fn hyper_failure(position: u64, variable: &str) -> Self {
        Self {
            state: format!("s{position}.{variable}"),
            parameters: format!("f{position}.{variable}"),
        }
    }
}

/// The state an expression reads: a declared copy, or a candidate post-state
/// that takes literals for the fields an operation may write and the base
/// copy's constants for every other field (FR-120 "Post-states").
#[derive(Clone, Debug)]
pub(crate) enum StateRef {
    /// A declared copy.
    Copy(StateCopy),
    /// A candidate over `base`.
    Candidate {
        /// The copy the unwritten fields keep.
        base: StateCopy,
        /// The literal of each written field, by (object, field) position.
        written: std::rc::Rc<Vec<((usize, usize), FieldTerms)>>,
    },
}

impl StateRef {
    /// The terms of `field` of `object` in this state, a candidate's
    /// literals copied under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn terms(
        &self,
        layout: &StateLayout,
        (object, field): (usize, usize),
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<FieldTerms>, Stop> {
        match self {
            Self::Copy(copy) => Ok(layout.terms(copy, object, field)),
            Self::Candidate { base, written } => {
                match written.iter().find(|(at, _)| *at == (object, field)) {
                    Some((_, terms)) => terms.checked_copy(bounds, storage).map(Some),
                    None => Ok(layout.terms(base, object, field)),
                }
            }
        }
    }
}

/// The SMT sort of one field's value constant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum FieldSort {
    /// `Bool`.
    Bool,
    /// `Int`, with the inclusive range its declared type admits.
    Int(Option<(StorageBox<Integer>, StorageBox<Integer>)>),
    /// The exact arithmetic sort of a required immutable field.
    Exact(ExactKind),
}

/// The name of a value type that has no SMT sort.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{0} has no SMT sort")]
struct NoSort(&'static str);

/// The sort `value_type` has, or the name of the type that has none, its
/// range's ends held under `bounds` and `storage`.
///
/// # Errors
/// The stop of copying or holding a range end.
fn sort_of(
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<FieldSort, NoSort>, Stop> {
    let held = |end: Integer| StorageBox::admitted(end, bounds, storage);
    Ok(match value_type {
        ValueType::Boolean => Ok(FieldSort::Bool),
        ValueType::Integer => Ok(FieldSort::Int(None)),
        ValueType::Int(interval) => Ok(FieldSort::Int(Some((
            held(interval.lower().checked_copy(bounds, storage)?)?,
            held(interval.upper().checked_copy(bounds, storage)?)?,
        )))),
        ValueType::Enum(shape) => {
            let count = shape.variants().count();
            Ok(FieldSort::Int(Some((
                held(Integer::zero())?,
                held(Integer::from(count.saturating_sub(1)))?,
            ))))
        }
        ValueType::Rational(_) => Err(NoSort("a Rational")),
        ValueType::Decimal(_) => Err(NoSort("a Decimal")),
        ValueType::Float(_) => Err(NoSort("a Float")),
        ValueType::Quantity(_) => Err(NoSort("a Quantity")),
        ValueType::BoundedQuantity(_) => Err(NoSort("a BoundedQuantity")),
        ValueType::CarriedQuantity(_) => Err(NoSort("a CarriedQuantity")),
        ValueType::Map(_) => Err(NoSort("a Map")),
        ValueType::Text(_) => Err(NoSort("a Text")),
        ValueType::String => Err(NoSort("a String")),
        ValueType::Bytes => Err(NoSort("Bytes")),
        ValueType::JsonObject => Err(NoSort("JsonObject")),
        ValueType::Uuid => Err(NoSort("a Uuid")),
        ValueType::Timestamp => Err(NoSort("a Timestamp")),
        ValueType::Option(_) => Err(NoSort("an Option")),
        ValueType::Composite(_) => Err(NoSort("a record, tuple or union")),
        ValueType::Collection(_) => Err(NoSort("a collection")),
        ValueType::Reference(_) => Err(NoSort("a Reference")),
        ValueType::ClockReference => Err(NoSort("a ClockReference")),
        ValueType::Population(_) => Err(NoSort("a Population")),
    })
}

/// The supported SMT sort and declared range of an operation parameter or
/// result type.
pub(crate) fn translated_sort(
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<FieldSort, &'static str>, Stop> {
    sort_of(value_type, bounds, storage).map(|result| result.map_err(|error| error.0))
}

/// One field of one object.
#[derive(Clone, Debug)]
pub(crate) struct FieldLayout {
    name: String,
    optional: bool,
    sort: FieldSort,
}

impl FieldLayout {
    /// The field's declared name.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// Whether the field may be absent.
    pub(crate) const fn is_optional(&self) -> bool {
        self.optional
    }

    /// The sort of the field's value constant.
    pub(crate) const fn sort(&self) -> &FieldSort {
        &self.sort
    }

    fn has_representation(&self) -> bool {
        self.sort == FieldSort::Exact(ExactKind::Decimal)
    }

    pub(super) fn constants(&self) -> u64 {
        1 + u64::from(self.optional || self.has_representation())
    }
}

/// One universe object and its fields.
#[derive(Clone, Debug)]
pub(crate) struct ObjectLayout {
    key: String,
    fields: Vec<FieldLayout>,
}

impl ObjectLayout {
    /// The object's fields in ascending name order.
    pub(crate) fn fields(&self) -> &[FieldLayout] {
        &self.fields
    }
}

/// The terms of one field at one copy: the value constant and, for an
/// optional field, the presence constant.
#[derive(Debug)]
pub(crate) struct FieldTerms {
    /// The value constant.
    pub value: Term,
    /// The presence constant; `None` for a required field.
    pub present: Option<Term>,
}

impl FieldTerms {
    /// A copy of the terms under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            value: self.value.checked_copy(bounds, storage)?,
            present: self
                .present
                .as_ref()
                .map(|present| present.checked_copy(bounds, storage))
                .transpose()?,
        })
    }
}

/// The objects and fields every state copy of a subject declares.
#[derive(Clone, Debug)]
pub(crate) struct StateLayout {
    objects: Vec<ObjectLayout>,
}

/// The term a `Value` of a supported sort denotes, an integer copied under
/// `bounds` and `storage`.
///
/// # Errors
/// The stop of a copy.
pub(crate) fn value_term(
    value: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Term>, Stop> {
    Ok(match value {
        Value::Boolean(value) => Some(Term::literal(*value)),
        Value::Integer(value) => Some(Term::Int(value.checked_copy(bounds, storage)?)),
        Value::Enum(member) => Some(Term::int(i64::from(member.rank()))),
        _ => None,
    })
}

impl StateLayout {
    /// The layout of `subject`'s objects, its ranges held under `bounds` and
    /// `storage`.
    ///
    /// # Errors
    ///
    /// [`Refusal::FieldSort`] naming the first field, in object and
    /// field order, whose sort has no SMT form;
    /// [`Refusal::ConstantName`] for a name that cannot be
    /// printed; the stop of holding a range.
    pub(crate) fn of(
        subject: &SymbolicSubject<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, SmtEncodingRefusal> {
        Self::with_exact(subject, None, bounds, storage)
    }

    pub(super) fn with_exact(
        subject: &SymbolicSubject<'_>,
        mut footprint: Option<&mut ExactModelFootprint>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, SmtEncodingRefusal> {
        // Names first, then sorts, in the order of FR-315's refusal table.
        for object in &subject.objects {
            for name in std::iter::once(&object.key).chain(object.fields.iter().map(|f| &f.name)) {
                if name.chars().any(|c| c == '.') {
                    return Err(Refusal::ConstantName { name: name.clone() }.into());
                }
            }
            for field in &object.fields {
                symbol(&format!("s0.{}.{}.present", object.key, field.name))?;
            }
        }
        let mut objects = Vec::new();
        for object in &subject.objects {
            let mut fields = Vec::new();
            for field in &object.fields {
                let sort = match (&field.value_type, footprint.is_some() && !field.optional) {
                    (ValueType::Rational(_), true) => Ok(FieldSort::Exact(ExactKind::Rational)),
                    (ValueType::Decimal(_), true) => Ok(FieldSort::Exact(ExactKind::Decimal)),
                    (other, _) => sort_of(other, bounds, storage)?,
                }
                .map_err(|NoSort(sort)| Refusal::FieldSort {
                    object: object.key.clone(),
                    field: field.name.clone(),
                    sort,
                })?;
                if let (FieldSort::Exact(_), Some(footprint)) = (&sort, footprint.as_deref_mut()) {
                    footprint.record_exact_field();
                }
                fields.push(FieldLayout {
                    name: field.name.clone(),
                    optional: field.optional,
                    sort,
                });
            }
            objects.push(ObjectLayout {
                key: object.key.clone(),
                fields,
            });
        }
        Ok(Self { objects })
    }

    /// The objects in ascending key order.
    pub(crate) fn objects(&self) -> &[ObjectLayout] {
        &self.objects
    }

    /// Match a solver model's complete initial state against the same
    /// field and presence constants used by the initial-state predicate.
    pub(crate) fn model_initial_index<'m>(
        &self,
        subject: &SymbolicSubject<'_>,
        lookup: impl Fn(&str) -> Option<&'m Value>,
        bounds: &Bounds,
    ) -> Result<Option<usize>, Stop> {
        let copy = StateCopy::at(0);
        for (index, state) in subject.initial.iter().enumerate() {
            bounds.poll()?;
            let mut same = true;
            for (object, values) in self.objects.iter().zip(state) {
                for (field, value) in object.fields.iter().zip(values) {
                    bounds.poll()?;
                    if field.optional {
                        let present = Self::constant_name(&copy, object, field, ".present");
                        same &= matches!(lookup(&present), Some(Value::Boolean(found)) if *found == value.is_some());
                    }
                    let Some(value) = value else {
                        same &= field.optional;
                        continue;
                    };
                    let name = Self::constant_name(&copy, object, field, "");
                    same &= match (value, lookup(&name)) {
                        (Value::Boolean(expected), Some(Value::Boolean(found))) => {
                            expected == found
                        }
                        (Value::Integer(expected), Some(Value::Integer(found))) => {
                            expected == found
                        }
                        (Value::Enum(expected), Some(Value::Integer(found))) => {
                            found == &Integer::from(i64::from(expected.rank()))
                        }
                        _ => false,
                    };
                }
            }
            if same {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    fn constant(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        suffix: &str,
    ) -> Term {
        Term::constant(Self::constant_name(copy, object, field, suffix))
    }

    pub(super) fn constant_name(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        suffix: &str,
    ) -> String {
        let plain = format!("{}.{}.{}{suffix}", copy.name(), object.key, field.name);
        // The layout validated that the name prints, quoted or not.
        symbol(&plain).unwrap_or(plain)
    }

    /// The terms of `field` of `object` at `copy`.
    pub(crate) fn terms(
        &self,
        copy: &StateCopy,
        object: usize,
        field: usize,
    ) -> Option<FieldTerms> {
        let object = self.objects.get(object)?;
        let field = object.fields.get(field)?;
        Some(FieldTerms {
            value: Self::constant(copy, object, field, ""),
            present: field
                .optional
                .then(|| Self::constant(copy, object, field, ".present")),
        })
    }

    /// Declare every constant of `copy`, in ascending (object, field) order;
    /// an optional field's value constant precedes its presence constant.
    ///
    /// # Errors
    /// The stop of the script's reservation.
    pub(crate) fn declare(&self, copy: &StateCopy, script: &mut Script) -> Result<(), Stop> {
        for object in &self.objects {
            for field in &object.fields {
                for (suffix, sort) in std::iter::once((
                    "",
                    match field.sort {
                        FieldSort::Bool => Sort::Bool,
                        FieldSort::Int(_) => Sort::Int,
                        FieldSort::Exact(_) => Sort::Real,
                    },
                ))
                .chain(field.optional.then_some((".present", Sort::Bool)))
                .chain(field.has_representation().then_some((".repr", Sort::Int)))
                {
                    if let Term::Const(name) = &Self::constant(copy, object, field, suffix) {
                        script.declare(name, sort)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The range assertion of each ranged value constant of `copy`, in
    /// declaration order, its ends copied under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn ranges(
        &self,
        copy: &StateCopy,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<Term>, Stop> {
        let mut ranges = Vec::new();
        for object in &self.objects {
            for field in &object.fields {
                if let FieldSort::Int(Some((lower, upper))) = &field.sort {
                    let constant = Self::constant(copy, object, field, "");
                    ranges.push(constant.within(lower, upper, bounds, storage)?);
                }
            }
        }
        Ok(ranges)
    }

    /// The initial-state predicate on `copy`: some initial state of
    /// `subject` holds there, field for field, its literals copied under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// [`Refusal::ItemForm`] when an initial value is of no
    /// supported sort; the stop of a copy.
    pub(crate) fn initial(
        &self,
        copy: &StateCopy,
        subject: &SymbolicSubject<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Term, SmtEncodingRefusal> {
        let mut states: Vec<Term> = Vec::new();
        for state in &subject.initial {
            let mut conjuncts = Vec::new();
            for (object_index, (object, values)) in self.objects.iter().zip(state).enumerate() {
                for (field_index, (field, value)) in object.fields.iter().zip(values).enumerate() {
                    let constant = Self::constant(copy, object, field, "");
                    let present = Self::constant(copy, object, field, ".present");
                    match value {
                        None => conjuncts.push(present.not()),
                        Some(value) => {
                            let term = match (field.sort(), value) {
                                (FieldSort::Exact(ExactKind::Rational), Value::Rational(value)) => {
                                    rational_term(value, bounds, storage)?
                                }
                                (FieldSort::Exact(ExactKind::Decimal), Value::Decimal(value)) => {
                                    let index = decimal_selector(
                                        subject,
                                        (object_index, field_index),
                                        value,
                                        bounds,
                                    )?
                                    .ok_or_else(|| {
                                        SmtEncodingRefusal::fault("initial decimal representation")
                                    })?;
                                    let selector = Self::constant(copy, object, field, ".repr");
                                    conjuncts.push(selector.equal(Term::Int(Integer::from(index))));
                                    decimal_term(value, bounds, storage)?
                                }
                                _ => value_term(value, bounds, storage)?.ok_or_else(|| {
                                    SmtEncodingRefusal::fault("an initial value of no SMT sort")
                                })?,
                            };
                            if field.optional {
                                conjuncts.push(present);
                            }
                            conjuncts.push(constant.equal(term));
                        }
                    }
                }
            }
            states.push(Term::all(conjuncts));
        }
        Ok(Term::any(states))
    }

    /// `field` of `object` agrees at `later` and `earlier` (FR-315 "Field
    /// equality"): for a required field `(= V<later> V<earlier>)`, for an
    /// optional field `(and (= P<later> P<earlier>) (or (not P<later>)
    /// (= V<later> V<earlier>)))`, so an absent field's value constant is not
    /// part of the state.
    pub(crate) fn unchanged(
        &self,
        later: &StateCopy,
        earlier: &StateCopy,
        object: usize,
        field: usize,
    ) -> Option<Term> {
        let layout = self.objects.get(object)?;
        let field_layout = layout.fields.get(field)?;
        let (is, was) = (
            self.terms(later, object, field)?,
            self.terms(earlier, object, field)?,
        );
        if field_layout.has_representation() {
            return Some(Term::all([
                is.value.equal(was.value),
                Self::constant(later, layout, field_layout, ".repr").equal(Self::constant(
                    earlier,
                    layout,
                    field_layout,
                    ".repr",
                )),
            ]));
        }
        Some(match (is.present, was.present) {
            (Some(is_present), Some(was_present)) => Term::all([
                self.terms(later, object, field)?
                    .present?
                    .equal(was_present),
                Term::any([is_present.not(), is.value.equal(was.value)]),
            ]),
            _ => is.value.equal(was.value),
        })
    }

    /// The field equalities of `later` with `earlier`, in declaration order.
    pub(crate) fn agreements(&self, later: &StateCopy, earlier: &StateCopy) -> Vec<Term> {
        let mut agreements = Vec::new();
        for (object, layout) in self.objects.iter().enumerate() {
            for field in 0..layout.fields.len() {
                agreements.extend(self.unchanged(later, earlier, object, field));
            }
        }
        agreements
    }

    /// Every exact field is unchanged even when a copy is past the native end.
    pub(super) fn exact_frames(&self, later: &StateCopy, earlier: &StateCopy) -> Vec<Term> {
        let mut frames = Vec::new();
        for (object, layout) in self.objects.iter().enumerate() {
            for (field, entry) in layout.fields.iter().enumerate() {
                if matches!(entry.sort(), FieldSort::Exact(_)) {
                    frames.extend(self.unchanged(later, earlier, object, field));
                }
            }
        }
        frames
    }
}

/// The first original row bearing this precise Decimal payload.
pub(super) fn decimal_selector(
    subject: &SymbolicSubject<'_>,
    (object, field): (usize, usize),
    value: &filament_exact::Decimal,
    bounds: &Bounds,
) -> Result<Option<usize>, Stop> {
    for (row, fields) in subject.initial.iter().enumerate() {
        bounds.poll()?;
        if matches!(&fields[object][field], Some(Value::Decimal(original)) if original.representation() == value.representation())
        {
            return Ok(Some(row));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod carried_quantity_tests {
    use super::{sort_of, NoSort};
    use ix_trace_rs::trace;

    fn carried() -> filament_exact::ValueType {
        let (bounds, storage) = crate::test_support::context();
        let unit = filament_exact::UnitId::Declared(
            filament_exact::NodeKey::construct(
                "fixture".to_owned(),
                vec![filament_exact::PathSegment::Text("unit".into())],
                5,
                &bounds,
                &storage,
            )
            .expect("a key"),
        );
        let domain = filament_exact::IntegerInterval::construct(
            filament_exact::Integer::from(-2_i64),
            filament_exact::Integer::from(2_i64),
            &bounds,
            &storage,
        )
        .expect("an interval");
        filament_exact::ValueType::CarriedQuantity(
            filament_exact::StorageBox::admitted(
                filament_exact::CarriedQuantityType::new(
                    unit,
                    filament_exact::QuantityCarrier::Integer {
                        domain,
                        rounding: filament_exact::RoundingMode::Exact,
                    },
                ),
                &bounds,
                &storage,
            )
            .expect("a small box"),
        )
    }

    /// FR-497: a carried quantity has no SMT sort; the layout names it.
    #[trace("FR-497-AC-2")]
    #[test]
    fn a_carried_quantity_has_no_sort() {
        let (bounds, storage) = crate::test_support::context();
        assert_eq!(
            sort_of(&carried(), &bounds, &storage)
                .expect("no stop")
                .err(),
            Some(NoSort("a CarriedQuantity"))
        );
    }

    /// FR-230-AC-71: a clock-place reference has no SMT sort; the layout names it.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_has_no_sort() {
        let (bounds, storage) = crate::test_support::context();
        assert_eq!(
            sort_of(
                &filament_exact::ValueType::ClockReference,
                &bounds,
                &storage
            )
            .expect("no stop")
            .err(),
            Some(NoSort("a ClockReference"))
        );
    }
}
