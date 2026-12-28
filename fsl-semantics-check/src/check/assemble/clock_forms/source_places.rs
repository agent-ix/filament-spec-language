// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock components retained from source type forms before data projection.

use filament_checked::model::timed::ClockPlaceStep;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{CollectionKind, NodeKey, Stop, ValueType};
use fsl_forms::{BuiltinType, DeclarationForm, NameForm, TypeForm, TypeFormHead};
use ix_trace_rs::implements;

use crate::check::lowering::{
    clock_map_shape, clock_type_identity, collection_kind, write_clock_map_prefix, SourceClockEntry,
    SourceClockLayout, SourceClockMembers, SourceClockPlace,
};
use crate::check::type_form::TypeNames;
use crate::model::domain_package::{DomainPackage, DomainPackageRecord, ValueTypeRef};

/// Only clock layouts reachable from a retained source object's fields are
/// materialized; an unused chain of record types does not expand every prefix.
pub(in crate::check::assemble) fn needed_types(
    forms: &[DeclarationForm],
    names: &impl TypeNames,
    package: &DomainPackage,
) -> (BTreeSet<NodeKey>, BTreeSet<NodeKey>) {
    let declarations: BTreeMap<NodeKey, &DeclarationForm> = forms
        .iter()
        .filter_map(|form| {
            if matches!(form, DeclarationForm::Alias(_)) {
                return None;
            }
            let name = super::written(form)?.declares?;
            let [ValueType::Composite(key)] = names.named_types(name) else {
                return None;
            };
            Some((key.clone(), form))
        })
        .collect();
    let mut pending = Vec::new();
    for record in &package.records {
        if let DomainPackageRecord::FieldMember(field) = record {
            if let ValueTypeRef::Resolved(value_type) = &field.value_type {
                composite_keys(value_type, &mut pending);
            }
        }
    }
    let roots = pending.iter().cloned().collect();
    let mut needed = BTreeSet::new();
    while let Some(key) = pending.pop() {
        if !needed.insert(key.clone()) {
            continue;
        }
        let Some(declaration) = declarations.get(&key) else {
            continue;
        };
        let Some(written) = super::written(declaration) else {
            continue;
        };
        let mut types = written.signature;
        while let Some(form) = types.pop() {
            types.extend(&form.arguments);
            if let TypeFormHead::Name(name) = &form.head {
                for value_type in names.named_types(&name.name) {
                    composite_keys(value_type, &mut pending);
                }
            }
        }
    }
    (roots, needed)
}

fn composite_keys(mut value_type: &ValueType, keys: &mut Vec<NodeKey>) {
    loop {
        match value_type {
            ValueType::Option(inner) => value_type = inner,
            ValueType::Collection(collection) => value_type = collection.element(),
            ValueType::Map(map) => value_type = map.values(),
            ValueType::Composite(key) => {
                keys.push(key.clone());
                return;
            }
            _ => return,
        }
    }
}

struct Pending<'a> {
    form: &'a TypeForm,
    place: SourceClockPlace,
    visiting: Vec<&'a str>,
}

pub(in crate::check::assemble) fn type_declarations(
    forms: &[DeclarationForm],
) -> BTreeMap<&str, &DeclarationForm> {
    forms
        .iter()
        .filter_map(|form| {
            let name = match form {
                DeclarationForm::Record(record) => &record.name.name,
                DeclarationForm::Tuple(tuple) => &tuple.name.name,
                DeclarationForm::Union(union) => &union.name.name,
                DeclarationForm::Alias(alias) => &alias.name.name,
                _ => return None,
            };
            Some((name.as_str(), form))
        })
        .collect()
}

pub(in crate::check::assemble) fn source_places(
    forms: &[DeclarationForm],
    names: &impl TypeNames,
    inherited: &BTreeMap<NodeKey, SourceClockLayout>,
    needed: &BTreeSet<NodeKey>,
) -> Result<BTreeMap<NodeKey, SourceClockLayout>, filament_exact::Stop> {
    let declarations = type_declarations(forms);
    let mut result = inherited.clone();
    let render =
        |form: &TypeForm| type_identity(form, names, inherited, &declarations, names.exact());
    for (name, declaration) in &declarations {
        let [ValueType::Composite(key)] = names.named_types(name) else {
            continue;
        };
        if !needed.contains(key) {
            continue;
        }
        let root = SourceClockPlace {
            path: Vec::new(),
            optional: false,
            bit: false,
            case: false,
            members: Vec::new(),
            slots: BTreeMap::new(),
        };
        let mut pending = Vec::new();
        members(declaration, root, vec![*name], &mut pending, &render)?;
        let mut places = Vec::new();
        while let Some(Pending {
            form,
            mut place,
            mut visiting,
        }) = pending.pop()
        {
            match &form.head {
                TypeFormHead::Builtin(BuiltinType::Clock) => places.push(place),
                TypeFormHead::Builtin(BuiltinType::Option) => {
                    if let [inner] = form.arguments.as_slice() {
                        place.bit = !place.optional;
                        place.optional = true;
                        pending.push(Pending {
                            form: inner,
                            place,
                            visiting,
                        });
                    }
                }
                TypeFormHead::Collection(kind) => {
                    if let [inner] = form.arguments.as_slice() {
                        let (min, max) = match form.bounds.as_slice() {
                            [] => (0, None),
                            [min, max] => match (min.parse(), max.parse()) {
                                (Ok(min), Ok(max)) => (min, Some(max)),
                                _ => continue,
                            },
                            _ => continue,
                        };
                        place.path.push(ClockPlaceStep::Slot(
                            filament_checked::construct::clock_collection_shape(
                                kind.is_ordered(),
                                kind.is_unique(),
                                min,
                                max,
                                false,
                            ),
                        ));
                        place.bit = false;
                        place.case = false;
                        let identity = render(inner)?;
                        place
                            .slots
                            .insert(place.path.len().saturating_sub(1), identity.clone());
                        place.members.push((identity, None));
                        pending.push(Pending {
                            form: inner,
                            place,
                            visiting,
                        });
                    }
                }
                TypeFormHead::Name(name) if !visiting.contains(&name.name.as_str()) => {
                    if let Some(declaration) = declarations.get(name.name.as_str()) {
                        visiting.push(&name.name);
                        members(declaration, place, visiting, &mut pending, &render)?;
                    } else if let [ValueType::Composite(key)] = names.named_types(&name.name) {
                        if let Some(layout) = inherited.get(key) {
                            for component in &layout.places {
                                let mut below = place.clone();
                                let offset = below.path.len();
                                below.path.extend(component.path.iter().cloned());
                                below.bit = !below.optional && component.bit;
                                below.case = !below.optional && component.case;
                                below.optional |= component.optional;
                                below.members.extend(component.members.iter().cloned());
                                below.slots.extend(
                                    component.slots.iter().map(|(index, identity)| {
                                        (index + offset, identity.clone())
                                    }),
                                );
                                places.push(below);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if !places.is_empty() {
            places.sort_by(|a, b| a.path.cmp(&b.path));
            result.insert(
                key.clone(),
                SourceClockLayout {
                    identity: names.exact().key_text(key)?,
                    members: clock_members(declaration, &declarations, &render)?,
                    places,
                },
            );
        }
    }
    Ok(result)
}

/// The type text of a member rendered `declared` whose authored field is
/// `optional`: the one spelling a place row and a clock entry share.
fn member_type_text(declared: String, optional: bool) -> String {
    if optional {
        format!("Option<{declared}>")
    } else {
        declared
    }
}

/// The clock entry the member typed `form` is, or `None` when it is a data
/// member: its type reaches `Clock` through `Option`s, collections of one
/// element type and aliases (FSpec FR-367 "Member entries").
fn clock_entry(
    form: &TypeForm,
    optional: bool,
    declarations: &BTreeMap<&str, &DeclarationForm>,
    render: &impl Fn(&TypeForm) -> Result<String, Stop>,
) -> Result<Option<SourceClockEntry>, Stop> {
    let mut current = form;
    let mut collections = Vec::new();
    for _ in 0..64 {
        match &current.head {
            TypeFormHead::Builtin(BuiltinType::Clock) => {
                let declared = render(form)?;
                return Ok(Some(SourceClockEntry {
                    member_type: member_type_text(declared, optional),
                    optional,
                    collections,
                }));
            }
            TypeFormHead::Builtin(BuiltinType::Option) => {
                let [inner] = current.arguments.as_slice() else {
                    return Ok(None);
                };
                current = inner;
            }
            TypeFormHead::Collection(kind) => {
                let [inner] = current.arguments.as_slice() else {
                    return Ok(None);
                };
                let (minimum, maximum) = match current.bounds.as_slice() {
                    [] => ("0".to_owned(), "unbounded".to_owned()),
                    [min, max] => (min.clone(), max.clone()),
                    _ => return Ok(None),
                };
                let kind = match (kind.is_ordered(), kind.is_unique()) {
                    (true, false) => "sequence",
                    (false, true) => "set",
                    (false, false) => "bag",
                    (true, true) => "ordered_set",
                };
                collections.push((kind.to_owned(), minimum, maximum));
                current = inner;
            }
            TypeFormHead::Name(name) => match declarations.get(name.name.as_str()) {
                Some(DeclarationForm::Alias(alias)) => current = &alias.target,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        }
    }
    Ok(None)
}

pub(in crate::check::assemble) fn clock_result(
    form: &TypeForm,
    declarations: &BTreeMap<&str, &DeclarationForm>,
    names: &impl TypeNames,
    selected: impl Fn(&NameForm) -> Result<Option<SourceClockEntry>, Stop>,
) -> Result<Option<SourceClockEntry>, Stop> {
    let mut form = form;
    let mut wrappers = 0;
    let mut aliases = 0;
    let mut member_type = String::new();
    let mut collections = Vec::new();
    loop {
        names.exact().bounds().poll()?;
        match &form.head {
            TypeFormHead::Builtin(BuiltinType::Clock) => {
                member_type.push_str("ix://filament/native/Clock");
                break;
            }
            TypeFormHead::Builtin(BuiltinType::Option) => {
                member_type.push_str("Option<");
            }
            TypeFormHead::Collection(kind) => {
                let (rendering, kind) = match kind {
                    CollectionKind::Sequence => ("Sequence<", "sequence"),
                    CollectionKind::Set => ("Set<", "set"),
                    CollectionKind::Bag => ("Bag<", "bag"),
                    CollectionKind::OrderedSet => ("OrderedSet<", "ordered_set"),
                };
                let (minimum, maximum) = match form.bounds.as_slice() {
                    [] => ("0".into(), "unbounded".into()),
                    [min, max] => (min.clone(), max.clone()),
                    _ => return Ok(None),
                };
                member_type.push_str(rendering);
                collections.push((kind.into(), minimum, maximum));
            }
            TypeFormHead::Name(name) => {
                if let Some(DeclarationForm::Alias(alias)) = declarations.get(name.name.as_str()) {
                    aliases += 1;
                    if aliases > declarations.len() {
                        return Ok(None);
                    }
                    form = &alias.target;
                    continue;
                }
                let Some(result) = selected(name)? else {
                    return Ok(None);
                };
                member_type.push_str(&result.member_type);
                collections.extend(result.collections);
                break;
            }
            _ => return Ok(None),
        }
        let [inner] = form.arguments.as_slice() else {
            return Ok(None);
        };
        form = inner;
        wrappers += 1;
    }
    member_type.extend(std::iter::repeat_n('>', wrappers));
    Ok(Some(SourceClockEntry {
        member_type,
        optional: false,
        collections,
    }))
}

/// Resolve the selected package member once, then follow its typed declaration links.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-610-AC-10")]
pub(in crate::check::assemble) fn selected_clock_result(
    records: &[DomainPackageRecord],
    name: &str,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Option<SourceClockEntry>, Stop> {
    use crate::model::intake::type_identity_segment;
    let mut selected = None;
    for record in records {
        exact.bounds().poll()?;
        let key = record.key();
        if matches!(
            record,
            DomainPackageRecord::AliasType(_)
                | DomainPackageRecord::OptionType(_)
                | DomainPackageRecord::SequenceType(_)
                | DomainPackageRecord::MapType(_)
        ) && type_identity_segment(&key.package, &key.node) == Some(name)
        {
            if selected.replace(record).is_some() {
                return Ok(None);
            }
        }
    }
    let Some(mut record) = selected else {
        return Ok(None);
    };
    let lookup = |key: &filament_checked::key::DeclarationKey| -> Result<_, Stop> {
        for record in records {
            exact.bounds().poll()?;
            if record.key() == key {
                return Ok(Some(record));
            }
        }
        Ok(None)
    };
    let mut member_type = String::new();
    let mut collections = Vec::new();
    let mut wrappers = 0;
    for _ in 0..records.len() {
        exact.bounds().poll()?;
        let next = match record {
            DomainPackageRecord::AliasType(alias) => &alias.target,
            DomainPackageRecord::OptionType(option) => {
                member_type.push_str("Option<");
                wrappers += 1;
                &option.inner
            }
            DomainPackageRecord::SequenceType(sequence) => {
                member_type.push_str("Sequence<");
                collections.push(("sequence".into(), "0".into(), "unbounded".into()));
                wrappers += 1;
                &sequence.items
            }
            DomainPackageRecord::MapType(map) => {
                let keys = match &map.keys {
                    ValueTypeRef::Package(key) => lookup(key)?,
                    _ => None,
                };
                if !write_clock_map_prefix(&mut member_type, |_| keys, &map.keys) {
                    return Ok(None);
                }
                let shape = clock_map_shape(map);
                collections.push((
                    collection_kind(shape).into(),
                    shape.min().to_string(),
                    shape.max().map_or_else(|| "unbounded".into(), |value| value.to_string()),
                ));
                wrappers += 1;
                &map.values
            }
            _ => return Ok(None),
        };
        match next {
            ValueTypeRef::Clock => {
                member_type.push_str("ix://filament/native/Clock");
                member_type.extend(std::iter::repeat_n('>', wrappers));
                return Ok(Some(SourceClockEntry {
                    member_type,
                    optional: false,
                    collections,
                }));
            }
            ValueTypeRef::Package(key) => {
                let Some(next) = lookup(key)? else {
                    return Ok(None);
                };
                record = next;
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// The authored members of `declaration` when one of them is a clock.
fn clock_members(
    declaration: &DeclarationForm,
    declarations: &BTreeMap<&str, &DeclarationForm>,
    render: &impl Fn(&TypeForm) -> Result<String, Stop>,
) -> Result<Option<SourceClockMembers>, Stop> {
    let entry = |form: &TypeForm, optional: bool| clock_entry(form, optional, declarations, render);
    let members = match declaration {
        DeclarationForm::Record(record) => SourceClockMembers::Record(
            record
                .fields
                .iter()
                .map(|field| Ok((field.name.clone(), entry(&field.type_form, field.optional)?)))
                .collect::<Result<_, Stop>>()?,
        ),
        DeclarationForm::Tuple(tuple) => SourceClockMembers::Tuple(
            tuple
                .elements
                .iter()
                .map(|form| entry(form, false))
                .collect::<Result<_, Stop>>()?,
        ),
        DeclarationForm::Union(union) => SourceClockMembers::Union(
            union
                .members
                .iter()
                .map(|member| {
                    Ok((
                        member.name.name.clone(),
                        member
                            .payload
                            .iter()
                            // The payload's own `Option` is part of its rendering.
                            .map(|form| entry(form, false))
                            .collect::<Result<_, Stop>>()?,
                    ))
                })
                .collect::<Result<_, Stop>>()?,
        ),
        _ => return Ok(None),
    };
    let holds = match &members {
        SourceClockMembers::Record(fields) => fields.iter().any(|(_, entry)| entry.is_some()),
        SourceClockMembers::Tuple(positions) => positions.iter().any(Option::is_some),
        SourceClockMembers::Union(cases) => cases
            .iter()
            .any(|(_, payload)| payload.iter().any(Option::is_some)),
    };
    Ok(holds.then_some(members))
}

fn members<'a>(
    declaration: &'a DeclarationForm,
    at: SourceClockPlace,
    visiting: Vec<&'a str>,
    pending: &mut Vec<Pending<'a>>,
    render: &impl Fn(&TypeForm) -> Result<String, Stop>,
) -> Result<(), Stop> {
    match declaration {
        DeclarationForm::Record(record) => {
            for field in &record.fields {
                let mut place = at.clone();
                place.path.push(ClockPlaceStep::Field(field.name.clone()));
                place.bit = field.optional && !place.optional;
                place.case = false;
                place.optional |= field.optional;
                let declared = render(&field.type_form)?;
                place.members.push((
                    member_type_text(declared, field.optional),
                    Some(format!("{}/{}", record.name.name, field.name)),
                ));
                pending.push(Pending {
                    form: &field.type_form,
                    place,
                    visiting: visiting.clone(),
                });
            }
        }
        DeclarationForm::Tuple(tuple) => {
            for (position, form) in tuple.elements.iter().enumerate() {
                let mut place = at.clone();
                place.path.push(ClockPlaceStep::Field(position.to_string()));
                place.bit = false;
                place.case = false;
                place.members.push((render(form)?, None));
                pending.push(Pending {
                    form,
                    place,
                    visiting: visiting.clone(),
                });
            }
        }
        DeclarationForm::Union(union) => {
            for member in &union.members {
                for form in &member.payload {
                    let mut place = at.clone();
                    place
                        .path
                        .push(ClockPlaceStep::Union(member.name.name.clone()));
                    place.case = !place.optional && place.path.len() == 1;
                    place.bit = false;
                    place.optional = true;
                    place.members.push((render(form)?, None));
                    pending.push(Pending {
                        form,
                        place,
                        visiting: visiting.clone(),
                    });
                }
            }
        }
        DeclarationForm::Alias(alias) => pending.push(Pending {
            form: &alias.target,
            place: at,
            visiting,
        }),
        _ => {}
    }
    Ok(())
}

fn type_identity(
    form: &TypeForm,
    names: &impl TypeNames,
    inherited: &BTreeMap<NodeKey, SourceClockLayout>,
    declarations: &BTreeMap<&str, &DeclarationForm>,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<String, Stop> {
    enum Part<'a> {
        Form(&'a TypeForm),
        Text(&'static str),
    }
    let mut pending = vec![Part::Form(form)];
    let mut output = String::new();
    while let Some(part) = pending.pop() {
        let form = match part {
            Part::Form(form) => form,
            Part::Text(text) => {
                output.push_str(text);
                continue;
            }
        };
        if let Ok(value_type) = crate::check::type_form::resolve_form(names, form) {
            let nominal = |key: &NodeKey| inherited.get(key).map(|layout| layout.identity.clone());
            if let Some(identity) = clock_type_identity(&value_type, nominal, exact)? {
                output.push_str(&identity);
                continue;
            }
        }
        match &form.head {
            TypeFormHead::Builtin(BuiltinType::Clock) => {
                output.push_str("ix://filament/native/Clock")
            }
            TypeFormHead::Name(name) => match declarations.get(name.name.as_str()) {
                Some(DeclarationForm::Alias(alias)) => pending.push(Part::Form(&alias.target)),
                _ => output.push_str(&spelling(form)),
            },
            TypeFormHead::Builtin(BuiltinType::Option) => {
                output.push_str("Option<");
                pending.push(Part::Text(">"));
                if let Some(inner) = form.arguments.first() {
                    pending.push(Part::Form(inner));
                }
            }
            TypeFormHead::Collection(kind) => {
                output.push_str(match kind {
                    CollectionKind::Sequence => "Sequence<",
                    CollectionKind::Set => "Set<",
                    CollectionKind::Bag => "Bag<",
                    CollectionKind::OrderedSet => "OrderedSet<",
                });
                pending.push(Part::Text(">"));
                if let Some(inner) = form.arguments.first() {
                    pending.push(Part::Form(inner));
                }
            }
            _ => output.push_str(&spelling(form)),
        }
    }
    Ok(output)
}

fn spelling(form: &TypeForm) -> String {
    enum Part<'a> {
        Form(&'a TypeForm),
        Text(&'a str),
        Bound(&'a TypeForm),
    }
    let mut pending = vec![Part::Form(form)];
    let mut rendered = String::new();
    while let Some(part) = pending.pop() {
        let form = match part {
            Part::Text(text) => {
                rendered.push_str(text);
                continue;
            }
            Part::Bound(form) => {
                if !form.bounds.is_empty() {
                    rendered.push('[');
                    for (position, bound) in form.bounds.iter().enumerate() {
                        if position != 0 {
                            let semicolon = match form.head {
                                TypeFormHead::Builtin(
                                    BuiltinType::Rational | BuiltinType::Decimal,
                                ) => position == 2 || position == 4,
                                TypeFormHead::Builtin(BuiltinType::Text | BuiltinType::Int) => {
                                    position == 2
                                }
                                _ => false,
                            };
                            rendered.push_str(if semicolon { "; " } else { ", " });
                        }
                        rendered.push_str(bound);
                    }
                    rendered.push(']');
                }
                continue;
            }
            Part::Form(form) => form,
        };
        let name = match &form.head {
            TypeFormHead::Builtin(builtin) => match builtin {
                BuiltinType::Boolean => "Boolean",
                BuiltinType::Integer => "Integer",
                BuiltinType::Int => "Int",
                BuiltinType::Rational => "Rational",
                BuiltinType::Decimal => "Decimal",
                BuiltinType::Float32 => "Float32",
                BuiltinType::Float64 => "Float64",
                BuiltinType::Text => "Text",
                BuiltinType::Option => "Option",
                BuiltinType::Map => "Map",
                BuiltinType::Reference => "Reference",
                BuiltinType::Quantity => "Quantity",
                BuiltinType::Clock => "ix://filament/native/Clock",
            },
            TypeFormHead::Collection(kind) => match kind {
                CollectionKind::Sequence => "Sequence",
                CollectionKind::Set => "Set",
                CollectionKind::Bag => "Bag",
                CollectionKind::OrderedSet => "OrderedSet",
            },
            TypeFormHead::Population => "Population",
            TypeFormHead::Name(name) => &name.name,
            TypeFormHead::UnitExpression(terms) => {
                for (position, term) in terms.iter().enumerate() {
                    if position != 0 {
                        rendered.push_str(" * ");
                    }
                    rendered.push_str(&term.name.name);
                    if let Some((power, _)) = &term.exponent {
                        rendered.push('^');
                        rendered.push_str(&power.to_string());
                    }
                }
                continue;
            }
        };
        rendered.push_str(name);
        pending.push(Part::Bound(form));
        if !form.arguments.is_empty() {
            rendered.push('<');
            pending.push(Part::Text(">"));
            for (position, argument) in form.arguments.iter().enumerate().rev() {
                pending.push(Part::Form(argument));
                if position != 0 {
                    pending.push(Part::Text(", "));
                }
            }
        }
    }
    rendered
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use crate::check::PackageDeclarations;
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::model::domain_package::{
        DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
        RecordValueTypeRecord, ValueTypeRef,
    };
    use crate::model::intake::SelectedModels;
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use ix_trace_rs::trace;

    #[trace("FR-569-AC-15", "TC-1940", "FR-088-AC-13", "TC-2360")]
    #[test]
    fn resolved_source_record_members_keep_the_record_fields_clock_places() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile P = \"filament.temporal.complete/v1\";\n\
            model M = \"test/clocks\";\n\
            dimension Time; unit ms : Time = rational(1, 1); time M dense unit ms;\n\
            record W { c: Clock; }\n\
            record Wrapper { w: W; }\n\
            object Order { w: W; nested: Wrapper; collection: Sequence<W>[0, 2]; model_w: M::Timer; }\n";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "source-clock-record"),
            "source.fsl",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("parse");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("build source forms");
        let package = DomainPackage::new(
            DomainPackageRef {
                identity: "test/clocks".to_owned(),
            },
            vec![
                DomainPackageRecord::ObjectType(ObjectTypeRecord {
                    key: DeclarationKey {
                        package: "test/clocks".to_owned(),
                        node: "ix://test/clocks/Anchor".to_owned(),
                    },
                    interface_features: None,
                    abstract_type: false,
                    supertypes: Vec::new(),
                }),
                DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                    key: DeclarationKey {
                        package: "test/clocks".to_owned(),
                        node: "ix://test/clocks/Timer".to_owned(),
                    },
                    identity_fields: Vec::new(),
                    supertypes: Vec::new(),
                }),
                DomainPackageRecord::FieldMember(FieldMemberRecord {
                    key: DeclarationKey {
                        package: "test/clocks".to_owned(),
                        node: "ix://test/clocks/Timer/c".to_owned(),
                    },
                    owner: DeclarationKey {
                        package: "test/clocks".to_owned(),
                        node: "ix://test/clocks/Timer".to_owned(),
                    },
                    value_type: ValueTypeRef::Clock,
                    multiplicity: Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: false,
                    },
                    presence: filament_exact::Presence::Required,
                    subsets: Vec::new(),
                    redefines: None,
                    position: 0,
                }),
            ],
        );
        let selected = SelectedModels::fixture(
            "M",
            fsl_foundation::Span { start: 0, end: 1 },
            package,
            ModelNormalizationLimits::UNLIMITED,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .expect("admitted model");
        let declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "test/source-clock-record".to_owned(),
            unit,
            selected,
            Vec::new(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .expect("assemble the record's clock-bearing source member");
        let source_model = declarations
            .models
            .iter()
            .find(|model| model.alias() == Some(""))
            .expect("source model");
        let paths: Vec<_> = source_model
            .clock_places()
            .iter()
            .map(|place| place.path.clone())
            .collect();
        assert!(
            paths.contains(&vec![
                ClockPlaceStep::Field("w".to_owned()),
                ClockPlaceStep::Field("c".to_owned())
            ]),
            "{paths:?}"
        );
        assert!(
            paths.contains(&vec![
                ClockPlaceStep::Field("model_w".to_owned()),
                ClockPlaceStep::Field("c".to_owned())
            ]),
            "{paths:?}"
        );
        assert!(
            paths.contains(&vec![
                ClockPlaceStep::Field("nested".to_owned()),
                ClockPlaceStep::Field("w".to_owned()),
                ClockPlaceStep::Field("c".to_owned())
            ]),
            "{paths:?}"
        );
        assert!(
            paths.contains(&vec![
                ClockPlaceStep::Field("collection".to_owned()),
                ClockPlaceStep::Slot(filament_checked::construct::clock_collection_shape(
                    true,
                    false,
                    0,
                    Some(2),
                    false
                )),
                ClockPlaceStep::Field("c".to_owned())
            ]),
            "{paths:?}"
        );
        let w = source_model
            .clock_places()
            .iter()
            .find(|place| {
                place.path
                    == vec![
                        ClockPlaceStep::Field("w".to_owned()),
                        ClockPlaceStep::Field("c".to_owned()),
                    ]
            })
            .expect("w.c");
        assert!(!w.optional);
        assert_eq!(
            w.members.last().expect("clock member row").0,
            "ix://filament/native/Clock"
        );
        let rows = w.rows();
        let expected_w_identity = "test/source-clock-record:[\"W\",]:0";
        assert_eq!(rows[0].member_type, expected_w_identity);
        assert_eq!(rows[0].member_type, rows[1].declaring_type);
        assert!(!rows[0].member_type.contains("resolved:"));
        assert!(!rows[0].member_type.contains("Composite("));
        let nested = source_model
            .clock_places()
            .iter()
            .find(|place| {
                place.path
                    == vec![
                        ClockPlaceStep::Field("nested".to_owned()),
                        ClockPlaceStep::Field("w".to_owned()),
                        ClockPlaceStep::Field("c".to_owned()),
                    ]
            })
            .expect("nested.w.c")
            .rows();
        let record_field_row = nested
            .iter()
            .find(|row| row.member_identity == "Wrapper/w")
            .expect("record field Wrapper.w typed W");
        assert_eq!(record_field_row.member_type, expected_w_identity);
        assert_eq!(rows[0].member_type, record_field_row.member_type);
        assert_eq!(rows[0].member_type, nested[1].member_type);
        assert_eq!(nested[1].member_type, nested[2].declaring_type);
        let collection = source_model.clock_places().iter().find(|place| {
            matches!(place.path.first(), Some(ClockPlaceStep::Field(name)) if name == "collection")
        }).expect("collection clock").rows();
        assert_eq!(collection[1].member_type, rows[0].member_type);
        assert_eq!(collection[1].member_type, collection[2].declaring_type);
    }
}
