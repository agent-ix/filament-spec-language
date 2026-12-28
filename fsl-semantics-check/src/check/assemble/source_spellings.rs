// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain the names discarded when source member types are resolved.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, OriginalDeclarationKey, Stop, ValueType};
use fsl_forms::{BuiltinType, DeclarationForm, ObjectMemberForm, TypeForm, TypeFormHead};
use ix_trace_rs::implements;

use super::{
    clock_forms, resolution_error, source_member_declaration_key, AssemblyCause, AssemblyError,
    ModelSpellings, Names, RawSourceRef, SelectedModel, Unit, UnitNames,
};
use crate::check::exact_ops::Exact;
use crate::check::type_form::{resolve_form, TypeNames};
use crate::model::domain_package::DomainPackageRecord;
use crate::model::intake::type_identity_segment;
use crate::model::spelling::{
    AliasNode, AliasTree, MemberSlot, SourceClockEntry, SourceSpellings, TypeView,
};

pub(super) fn build_for_models(
    unit: &Unit,
    names: &Names,
    spellings: &ModelSpellings,
    source_owners: &BTreeMap<String, RawSourceRef>,
    models: &[SelectedModel],
    clock_results: &BTreeMap<DeclarationKey, SourceClockEntry>,
    exact: Exact<'_>,
) -> Result<BTreeMap<String, Arc<SourceSpellings>>, Stop> {
    models
        .iter()
        .filter(|model| model.alias.is_empty())
        .map(|model| {
            Ok((
                model.view.domain_package().model_selection.identity.clone(),
                Arc::new(build(
                    unit,
                    names,
                    spellings,
                    source_owners,
                    model,
                    models,
                    clock_results,
                    exact,
                )?),
            ))
        })
        .collect()
}

pub(super) fn operation_result(
    form: Option<&TypeForm>,
    declarations: &BTreeMap<&str, &DeclarationForm>,
    names: &UnitNames<'_>,
    unit: &Unit,
    models: &[SelectedModel],
) -> Result<
    (
        Option<ValueType>,
        Option<crate::model::spelling::SourceClockEntry>,
    ),
    AssemblyError,
> {
    let Some(form) = form else {
        return Ok((None, None));
    };
    let clock = clock_forms::clock_result(form, declarations, names, |name| {
        let [alias, member] = name.segments.as_ref() else {
            return Ok(None);
        };
        let Some(selection) = names.spellings.selection(names.unit, alias) else {
            return Ok(None);
        };
        for model in models {
            names.exact().bounds().poll()?;
            let package = model.view.domain_package();
            if &package.model_selection == selection {
                return clock_forms::selected_clock_result(&package.records, member, names.exact());
            }
        }
        Ok(None)
    })
        .map_err(|stop| AssemblyError {
            cause: AssemblyCause::Stopped(stop),
            span: form.span,
        })?;
    if let Some(clock) = clock {
        return Ok((None, Some(clock)));
    }
    resolve_form(names, form)
        .map(|value| (Some(value), None))
        .map_err(|error| resolution_error(unit, error))
}

#[implements("FSpec-FR-450-AC-8")]
fn build(
    unit: &Unit,
    all_names: &Names,
    spellings: &ModelSpellings,
    owners: &BTreeMap<String, RawSourceRef>,
    source: &SelectedModel,
    models: &[SelectedModel],
    clock_results: &BTreeMap<DeclarationKey, SourceClockEntry>,
    exact: Exact<'_>,
) -> Result<SourceSpellings, Stop> {
    let owner_key = |name: &str| {
        source
            .view
            .domain_package()
            .records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::ObjectType(object)
                    if type_identity_segment(&object.key.package, &object.key.node)
                        == Some(name) =>
                {
                    Some(&object.key)
                }
                _ => None,
            })
    };
    let source_unit = unit
        .objects
        .iter()
        .find(|object| owner_key(&object.name.name).is_some())
        .and_then(|object| owners.get(&object.name.name));
    let names = all_names.in_unit(spellings, source_unit, exact);
    let mut result = SourceSpellings::default();
    for name in unit
        .composites
        .iter()
        .map(|record| &record.name.name)
        .chain(unit.enums.iter().map(|enumeration| &enumeration.name.name))
    {
        for value_type in names.named_types(name) {
            result.name_type(value_type, name);
        }
    }
    for object in &unit.objects {
        if owner_key(&object.name.name).is_some() {
            if let Some(key) = names.object_type_named(&object.name.name) {
                result.name_object(key, object.name.name.clone());
            }
        }
    }
    for unit in &unit.units {
        if let Some(id) = names.unit_named(&unit.name.name) {
            if let Some(key) = id.declared_key() {
                result.name_unit(key.clone(), unit.name.name.clone());
            }
        }
    }
    let mut model_aliases = BTreeSet::new();
    for model in models.iter().filter(|model| !model.alias.is_empty()) {
        if spellings.selection(source_unit, &model.alias)
            != Some(&model.view.domain_package().model_selection)
        {
            continue;
        }
        for record in &model.view.domain_package().records {
            let key = record.key();
            let Some(member) = type_identity_segment(&key.package, &key.node) else {
                continue;
            };
            let name = format!("{}::{member}", model.alias);
            match record {
                DomainPackageRecord::RecordValueType(_)
                | DomainPackageRecord::TupleValueType(_)
                | DomainPackageRecord::Enum(_)
                | DomainPackageRecord::ObjectType(_) => {
                    for value_type in names.named_types(&name) {
                        result.name_type(value_type, &name);
                    }
                    if let Some(key) = names.object_type_named(&name) {
                        result.name_object(key, name);
                    } else if let DomainPackageRecord::ObjectType(object) = record {
                        let original = OriginalDeclarationKey::construct(
                            object.key.package.clone(),
                            object.key.node.clone(),
                            exact.bounds(),
                            exact.storage(),
                        )?;
                        result.name_object(
                            EffectiveId::construct(
                                None,
                                original,
                                exact.bounds(),
                                exact.storage(),
                            )?,
                            name,
                        );
                    }
                }
                DomainPackageRecord::AliasType(_) => {
                    model_aliases.insert(name);
                }
                _ => {}
            }
        }
        for unit in &model.view.domain_package().units {
            let name = format!("{}::{}", model.alias, unit.name);
            if let Some(id) = names.unit_named(&name) {
                if let Some(key) = id.declared_key() {
                    result.name_unit(key.clone(), name);
                }
            }
        }
    }
    let aliases: BTreeMap<&str, &TypeForm> = unit
        .aliases
        .iter()
        .map(|alias| (alias.name.name.as_str(), &alias.target))
        .collect();
    for object in &unit.objects {
        let Some(owner) = owner_key(&object.name.name) else {
            continue;
        };
        for member in &object.members {
            match member {
                ObjectMemberForm::Field(field) => {
                    if let Some(tree) =
                        member_tree(&field.type_form, &names, &aliases, &model_aliases)
                    {
                        result.aliases(
                            MemberSlot::Field(source_member_declaration_key(
                                owner,
                                &field.name.name,
                            )),
                            tree,
                        );
                    }
                }
                ObjectMemberForm::Operation(operation) => {
                    let key = source_member_declaration_key(owner, &operation.name.name);
                    for (position, parameter) in operation.parameters.iter().enumerate() {
                        if let Some(tree) =
                            member_tree(&parameter.value_type, &names, &aliases, &model_aliases)
                        {
                            result.aliases(
                                MemberSlot::Parameter {
                                    operation: key.clone(),
                                    position,
                                },
                                tree,
                            );
                        }
                    }
                    if let Some(form) = &operation.result {
                        if let Some(clock) = clock_results.get(&key) {
                            result.add_clock_result(key, clock.clone());
                        } else if let Some(tree) =
                            member_tree(form, &names, &aliases, &model_aliases)
                        {
                            result.aliases(MemberSlot::Result(key), tree);
                        }
                    }
                }
                ObjectMemberForm::Population(_) => {}
            }
        }
    }
    Ok(result)
}

fn expanded<'a>(
    mut form: &'a TypeForm,
    aliases: &BTreeMap<&str, &'a TypeForm>,
    model_aliases: &BTreeSet<String>,
) -> (&'a TypeForm, Option<String>) {
    let mut name = None;
    for _ in 0..=aliases.len() {
        let TypeFormHead::Name(written) = &form.head else {
            break;
        };
        if let Some(target) = aliases.get(written.name.as_str()) {
            if name.is_none() {
                name = Some(written.name.clone());
            }
            form = target;
        } else {
            if model_aliases.contains(&written.name) && name.is_none() {
                name = Some(written.name.clone());
            }
            break;
        }
    }
    (form, name)
}

fn member_tree<'a>(
    form: &'a TypeForm,
    names: &impl TypeNames,
    aliases: &BTreeMap<&str, &'a TypeForm>,
    model_aliases: &BTreeSet<String>,
) -> Option<AliasTree> {
    let whole = resolve_form(names, form).ok()?;
    let (value_type, form) = match &whole {
        ValueType::Collection(collection) => {
            let (expanded, _) = expanded(form, aliases, model_aliases);
            (collection.element(), expanded.arguments.first())
        }
        ValueType::Reference(_) => return None,
        _ => (&whole, Some(form)),
    };
    let mut tree = AliasTree {
        nodes: vec![AliasNode::default()],
    };
    let mut pending = vec![(0, TypeView::Value(value_type), form)];
    while let Some((index, view, form)) = pending.pop() {
        let (form, alias) = form.map_or((None, None), |form| {
            let (form, alias) = expanded(form, aliases, model_aliases);
            (Some(form), alias)
        });
        if let Some(node) = tree.nodes.get_mut(index) {
            node.alias = alias;
        }
        for (position, child) in view.children().into_iter().enumerate() {
            let child_form = form.and_then(|form| match (&form.head, view) {
                (TypeFormHead::Builtin(BuiltinType::Option), _)
                | (TypeFormHead::Collection(_), _) => form.arguments.get(position),
                (
                    TypeFormHead::Builtin(BuiltinType::Quantity),
                    TypeView::Value(ValueType::CarriedQuantity(_)),
                ) => form.arguments.get(1),
                _ => None,
            });
            let child_index = tree.nodes.len();
            tree.nodes.push(AliasNode::default());
            if let Some(node) = tree.nodes.get_mut(index) {
                node.children.push(child_index);
            }
            pending.push((child_index, child, child_form));
        }
    }
    Some(tree)
}
