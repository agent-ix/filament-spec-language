// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-569: the unit's own `object` declarations as one synthetic domain
//! package, so a source object type is admitted, normalized, dispatched and
//! checked by the code that handles an object type a selected domain package
//! declares.
//!
//! [`build`] checks the declarations (supertypes, identity, members,
//! redefinitions, frames and types) and builds the same normalized records
//! domain intake builds: an [`ObjectTypeRecord`] per type, a
//! [`FieldMemberRecord`] per field, an [`OperationMemberRecord`] per
//! operation and a [`PopulationRecord`] per population. The package is
//! selected under the empty alias, which the unit cannot spell, and a name
//! of that package is written without a qualifier.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::key::DeclarationKey;
use filament_exact::Presence;
use fsl_forms::{
    BuiltinType, FrameEntryForm, ObjectFieldForm, ObjectForm, ObjectMemberForm,
    ObjectOperationForm, TypeForm, TypeFormHead,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::assemble::{source_member_type, AssemblyCause, AssemblyError, SourceObjectFault};
use super::exact_ops::Exact;
use super::lowering::strongly_connected;
use super::type_form::{resolve_form, TypeNames};
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, Extent, FieldMemberRecord, Multiplicity, NativeValueType,
    ObjectTypeRecord, OperationMemberRecord, OperationParameterRecord, OperationResult,
    PopulationRecord, ScalarTypeRecord, ScalarValueDomain, ValueTypeRef,
};
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;

/// The alias the source model is selected under: empty, so no `model`
/// declaration can take it and a qualified name never reaches it.
pub(crate) const ALIAS: &str = "";

/// `member` of the model selected under `alias`, as the unit writes it: the
/// member alone for the source model, `alias::member` for a domain package.
pub(crate) fn qualified(alias: &str, member: &str) -> String {
    if is_source_alias(alias) {
        member.to_owned()
    } else {
        format!("{alias}::{member}")
    }
}

/// Whether `alias` is the source model's: the model selected under no alias,
/// so the empty alias is the absence of a qualifier, not a spelling to match.
pub(crate) fn is_source_alias(alias: &str) -> bool {
    alias.is_empty()
}

/// Whether `name` is written without a qualifier, so it names a member of the
/// source model.
pub(crate) fn is_unqualified(name: &str) -> bool {
    is_source_alias(alias_of(name))
}

/// The alias a type name is written under: its first segment when qualified,
/// the source model's empty alias when not.
pub(crate) fn alias_of(name: &str) -> &str {
    name.split_once("::").map_or(ALIAS, |(alias, _)| alias)
}

/// What the build needs to know of the rest of the unit.
pub(super) struct Context<'a> {
    /// The source model's package identity.
    pub identity: &'a str,
    /// The names of the unit's other type declarations (records, tuples,
    /// unions, enums and aliases), which an `extends` entry may name by
    /// mistake.
    pub declared_types: &'a BTreeSet<String>,
    /// The selected domain packages, by the alias that selects each, whose
    /// value types and object types a field, parameter or result may name.
    pub foreign: &'a [(&'a str, &'a DomainPackage)],
    /// The bounds and storage the build's types are resolved and retained
    /// under.
    pub exact: Exact<'a>,
}

impl<'a> Context<'a> {
    /// The record the model-qualified `name` (`M::Total`) names.
    fn foreign_record(&self, name: &str) -> Option<&'a DomainPackageRecord> {
        let (alias, member) = name.split_once("::")?;
        let (_, package) = self.foreign.iter().find(|(held, _)| *held == alias)?;
        package.records.iter().find(|record| {
            let key = record.key();
            crate::model::intake::type_identity_segment(&key.package, &key.node) == Some(member)
        })
    }
}

/// One member's position: the declaring object and the index in its forms.
#[derive(Clone, Copy)]
struct Located {
    owner: usize,
    member: usize,
}

/// The source model's object declarations, indexed.
struct Model<'a> {
    objects: &'a [ObjectForm],
    /// Each object's index by name; the first declaration of a name.
    by_name: BTreeMap<&'a str, usize>,
    /// Each object's resolved direct supertypes, by index.
    supertypes: Vec<Vec<usize>>,
    /// Each object's proper ancestors, nearest first; empty for a type in a
    /// cycle.
    ancestors: Vec<Vec<usize>>,
}

impl<'a> Model<'a> {
    fn named(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    /// The fields `owner` declares or inherits, by name, nearest first.
    fn field(&self, object: usize, name: &str) -> Option<Located> {
        self.chain(object)
            .find_map(|owner| self.own_field(owner, name))
    }

    /// The operation `object` declares or inherits under `name`, nearest
    /// first.
    fn operation(&self, object: usize, name: &str) -> Option<Located> {
        self.chain(object)
            .find_map(|owner| self.own_operation(owner, name))
    }

    /// The field `owner` itself declares under `name`.
    fn own_field(&self, owner: usize, name: &str) -> Option<Located> {
        self.objects[owner]
            .members
            .iter()
            .position(|member| matches!(member, ObjectMemberForm::Field(field) if field.name.name == name))
            .map(|member| Located { owner, member })
    }

    /// The operation `owner` itself declares under `name`.
    fn own_operation(&self, owner: usize, name: &str) -> Option<Located> {
        self.objects[owner]
            .members
            .iter()
            .position(|member| matches!(member, ObjectMemberForm::Operation(operation) if operation.name.name == name))
            .map(|member| Located { owner, member })
    }

    /// `object` and its ancestors, nearest first.
    fn chain(&self, object: usize) -> impl Iterator<Item = usize> + '_ {
        std::iter::once(object).chain(self.ancestors[object].iter().copied())
    }

    fn type_key(&self, identity: &str, object: usize) -> DeclarationKey {
        node_key(identity, &self.objects[object].name.name)
    }
}

fn node_key(identity: &str, node: &str) -> DeclarationKey {
    DeclarationKey {
        package: identity.to_owned(),
        node: format!("ix://{identity}/{node}"),
    }
}

fn member_key(identity: &str, owner: &str, member: &str) -> DeclarationKey {
    node_key(identity, &format!("{owner}/{member}"))
}

fn one() -> Multiplicity {
    Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    }
}

fn missing(name: &str, span: Span) -> AssemblyError {
    AssemblyError {
        cause: AssemblyCause::UnresolvedTypeName {
            name: name.to_owned(),
        },
        span,
    }
}

/// A field or operation of an object type that the type neither declares nor
/// inherits.
fn missing_member(name: &str, span: Span) -> AssemblyError {
    fault(
        SourceObjectFault::MissingMember {
            name: name.to_owned(),
        },
        span,
    )
}

fn ambiguous(name: &str, candidates: Vec<Span>, span: Span) -> AssemblyError {
    AssemblyError {
        cause: AssemblyCause::AmbiguousTypeName {
            name: name.to_owned(),
            candidates,
            native: false,
        },
        span,
    }
}

/// A synthetic domain package and the identity fields of each declaration.
type SourceModel = (DomainPackage, BTreeMap<DeclarationKey, Vec<String>>);

/// The unit's object declarations as a synthetic domain package, or every
/// refusal the declarations earn.
pub(super) fn build(
    objects: &[ObjectForm],
    context: &Context<'_>,
) -> Result<SourceModel, Vec<AssemblyError>> {
    let mut errors = Vec::new();
    let mut by_name = BTreeMap::new();
    for (index, object) in objects.iter().enumerate() {
        by_name.entry(object.name.name.as_str()).or_insert(index);
    }
    let mut model = Model {
        objects,
        by_name,
        supertypes: vec![Vec::new(); objects.len()],
        ancestors: vec![Vec::new(); objects.len()],
    };
    resolve_supertypes(&mut model, context, &mut errors);
    for index in 0..objects.len() {
        check_object(&model, index, &mut errors);
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut effective_identity_fields = vec![Vec::new(); objects.len()];
    for index in 0..objects.len() {
        if !objects[index].identity.is_empty() {
            effective_identity_fields[index] = objects[index]
                .identity
                .iter()
                .map(|field| field.name.clone())
                .collect();
        } else if let Some(ancestor) = model.ancestors[index]
            .iter()
            .find(|ancestor| !effective_identity_fields[**ancestor].is_empty())
        {
            effective_identity_fields[index] = effective_identity_fields[*ancestor].clone();
        }
    }
    let identity_fields = (0..objects.len())
        .map(|index| {
            (
                model.type_key(context.identity, index),
                effective_identity_fields[index].clone(),
            )
        })
        .collect();
    let mut records = Vec::new();
    let mut scalars = Vec::new();
    for index in 0..objects.len() {
        records_of(
            &model,
            index,
            context,
            &mut records,
            &mut scalars,
            &mut errors,
        );
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    records.extend(scalars);
    let defined: BTreeSet<&DeclarationKey> = records.iter().map(DomainPackageRecord::key).collect();
    let foreign: BTreeSet<DeclarationKey> = records
        .iter()
        .flat_map(|record| match record {
            DomainPackageRecord::FieldMember(field) => vec![&field.value_type],
            DomainPackageRecord::OperationMember(operation) => operation
                .parameters
                .iter()
                .map(|parameter| &parameter.value_type)
                .chain(operation.result.iter().map(|result| &result.value_type))
                .collect(),
            _ => Vec::new(),
        })
        .filter_map(ValueTypeRef::as_package)
        .filter(|key| !defined.contains(key))
        .cloned()
        .collect();
    let mut package = DomainPackage::new(
        DomainPackageRef {
            identity: context.identity.to_owned(),
        },
        records,
    );
    package.foreign = foreign;
    Ok((package, identity_fields))
}

/// Each object's `extends` entries resolved to source object types, the
/// supertype cycles refused, and each acyclic type's ancestors.
fn resolve_supertypes(
    model: &mut Model<'_>,
    context: &Context<'_>,
    errors: &mut Vec<AssemblyError>,
) {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); model.objects.len()];
    for (index, object) in model.objects.iter().enumerate() {
        for supertype in &object.extends {
            if supertype.is_qualified() || context.declared_types.contains(&supertype.name) {
                errors.push(fault(
                    SourceObjectFault::NotAnObjectType {
                        name: supertype.name.clone(),
                    },
                    supertype.span,
                ));
            } else if let Some(target) = model.named(&supertype.name) {
                if !edges[index].contains(&target) {
                    edges[index].push(target);
                }
            } else {
                errors.push(missing(&supertype.name, supertype.span));
            }
        }
    }
    let mut cyclic = BTreeSet::new();
    for component in strongly_connected(&edges) {
        let loops = component.len() > 1
            || component
                .first()
                .is_some_and(|member| edges[*member].contains(member));
        if !loops {
            continue;
        }
        let members: BTreeSet<usize> = component.iter().copied().collect();
        let mut cycle = Vec::new();
        for &member in &component {
            cyclic.insert(member);
            for &target in &edges[member] {
                if members.contains(&target) {
                    cycle.push((
                        model.objects[member].name.name.clone(),
                        model.objects[target].name.name.clone(),
                    ));
                }
            }
        }
        cycle.sort();
        cycle.dedup();
        let first = component.iter().min().copied().unwrap_or_default();
        errors.push(AssemblyError {
            cause: AssemblyCause::SourceObject(SourceObjectFault::SupertypeCycle { edges: cycle }),
            span: model.objects[first]
                .extends
                .first()
                .map_or(model.objects[first].name.span, |entry| entry.span),
        });
    }
    for index in 0..model.objects.len() {
        if cyclic.contains(&index) {
            continue;
        }
        let mut ancestors = Vec::new();
        let mut seen = BTreeSet::from([index]);
        let mut frontier: VecDeque<usize> = edges[index].iter().copied().collect();
        while let Some(next) = frontier.pop_front() {
            if cyclic.contains(&next) || !seen.insert(next) {
                continue;
            }
            ancestors.push(next);
            frontier.extend(edges[next].iter().copied());
        }
        model.ancestors[index] = ancestors;
    }
    model.supertypes = edges;
}

/// The checks of one object declaration that need no other record: its
/// identity, its members' names, its redefinitions and its frames.
fn check_object(model: &Model<'_>, index: usize, errors: &mut Vec<AssemblyError>) {
    let object = &model.objects[index];
    let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
    for member in &object.members {
        let (name, span) = match member {
            ObjectMemberForm::Field(field) => (&field.name.name, field.name.span),
            ObjectMemberForm::Population(population) => {
                (&population.name.name, population.name.span)
            }
            ObjectMemberForm::Operation(operation) => (&operation.name.name, operation.name.span),
        };
        match seen.get(name.as_str()) {
            Some(first) => errors.push(ambiguous(name, vec![*first, span], span)),
            None => {
                seen.insert(name, span);
            }
        }
    }
    for name in &object.identity {
        if model.field(index, &name.name).is_none() {
            errors.push(missing_member(&name.name, name.span));
        }
    }
    for member in &object.members {
        match member {
            ObjectMemberForm::Field(field) => {
                if let Some(inherited) = model.ancestors[index]
                    .iter()
                    .find_map(|ancestor| model.own_field(*ancestor, &field.name.name))
                {
                    let first = field_span(model, inherited);
                    errors.push(ambiguous(
                        &field.name.name,
                        vec![first, field.name.span],
                        field.name.span,
                    ));
                }
            }
            ObjectMemberForm::Population(_) => {}
            ObjectMemberForm::Operation(operation) => {
                check_operation(model, index, operation, errors);
            }
        }
    }
}

fn field_span(model: &Model<'_>, located: Located) -> Span {
    match &model.objects[located.owner].members[located.member] {
        ObjectMemberForm::Field(field) => field.name.span,
        ObjectMemberForm::Population(population) => population.name.span,
        ObjectMemberForm::Operation(operation) => operation.name.span,
    }
}

fn check_operation(
    model: &Model<'_>,
    index: usize,
    operation: &ObjectOperationForm,
    errors: &mut Vec<AssemblyError>,
) {
    let inherited = model.ancestors[index]
        .iter()
        .find_map(|ancestor| model.own_operation(*ancestor, &operation.name.name));
    match (&operation.redefines, inherited) {
        (None, Some(inherited)) => {
            let first = field_span(model, inherited);
            errors.push(ambiguous(
                &operation.name.name,
                vec![first, operation.name.span],
                operation.name.span,
            ));
        }
        (Some(redefines), _) => {
            let declaring = model.named(&redefines.declaring.name);
            match declaring {
                Some(declaring) if model.ancestors[index].contains(&declaring) => {
                    if model.operation(declaring, &redefines.member.name).is_none() {
                        errors.push(missing_member(
                            &redefines.member.name,
                            redefines.member.span,
                        ));
                    }
                }
                _ => errors.push(missing(&redefines.declaring.name, redefines.declaring.span)),
            }
        }
        (None, None) => {}
    }
    let parameters: BTreeMap<&str, &TypeForm> = operation
        .parameters
        .iter()
        .map(|parameter| (parameter.name.name.as_str(), &parameter.value_type))
        .collect();
    for entry in &operation.frame {
        match entry {
            FrameEntryForm::ModifiesReceiver { field }
            | FrameEntryForm::ModifiesField { field } => {
                if model.field(index, &field.name).is_none() {
                    errors.push(missing_member(&field.name, field.span));
                }
            }
            FrameEntryForm::ModifiesTypeField { object, field } => {
                match model.named(&object.name) {
                    Some(target) => {
                        if model.field(target, &field.name).is_none() {
                            errors.push(missing_member(&field.name, field.span));
                        }
                    }
                    None => errors.push(missing(&object.name, object.span)),
                }
            }
            FrameEntryForm::Creates(object) => {
                if model.named(&object.name).is_none() {
                    errors.push(missing(&object.name, object.span));
                }
            }
            FrameEntryForm::DeletesReceiver(_) => {}
            FrameEntryForm::Deletes(name) => {
                let parameter = parameters.get(name.name.as_str());
                match (parameter, model.named(&name.name)) {
                    (Some(_), Some(_)) => {
                        errors.push(ambiguous(&name.name, vec![name.span], name.span))
                    }
                    (Some(form), None) => {
                        if !is_reference(form) {
                            errors.push(fault(
                                SourceObjectFault::NotAReference {
                                    name: name.name.clone(),
                                },
                                name.span,
                            ));
                        }
                    }
                    (None, Some(_)) => {}
                    (None, None) => errors.push(missing(&name.name, name.span)),
                }
            }
        }
    }
}

fn is_reference(form: &TypeForm) -> bool {
    matches!(form.head, TypeFormHead::Builtin(BuiltinType::Reference))
}

/// The records of one object: its type, fields, operations and populations.
fn records_of(
    model: &Model<'_>,
    index: usize,
    context: &Context<'_>,
    records: &mut Vec<DomainPackageRecord>,
    scalars: &mut Vec<DomainPackageRecord>,
    errors: &mut Vec<AssemblyError>,
) {
    let identity = context.identity;
    let object = &model.objects[index];
    let owner = model.type_key(identity, index);
    records.push(DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: owner.clone(),
        interface_features: None,
        abstract_type: object.abstract_span.is_some(),
        supertypes: model.supertypes[index]
            .iter()
            .map(|supertype| model.type_key(identity, *supertype))
            .collect(),
    }));
    let mut position = 0;
    for member in &object.members {
        match member {
            ObjectMemberForm::Field(field) => {
                let key = member_key(identity, &object.name.name, &field.name.name);
                match value_type(
                    model,
                    context,
                    &object.name.name,
                    &field.name.name,
                    &field.type_form,
                    scalars,
                    TypePosition::Input,
                ) {
                    Ok((value_type, multiplicity)) => {
                        records.push(DomainPackageRecord::FieldMember(field_record(
                            field,
                            key,
                            &owner,
                            (value_type, multiplicity),
                            position,
                        )))
                    }
                    Err(error) => errors.push(error),
                }
                position += 1;
            }
            ObjectMemberForm::Population(population) => {
                records.push(DomainPackageRecord::Population(PopulationRecord {
                    key: node_key(identity, &population.name.name),
                    member_types: vec![owner.clone()],
                    extent: Extent::Closed,
                    symmetric: population.symmetric,
                }));
            }
            ObjectMemberForm::Operation(operation) => {
                match operation_record(model, index, operation, context, scalars) {
                    Ok(record) => records.push(DomainPackageRecord::OperationMember(record)),
                    Err(mut found) => errors.append(&mut found),
                }
            }
        }
    }
}

fn field_record(
    field: &ObjectFieldForm,
    key: DeclarationKey,
    owner: &DeclarationKey,
    (value_type, multiplicity): (ValueTypeRef, Multiplicity),
    position: usize,
) -> FieldMemberRecord {
    FieldMemberRecord {
        key,
        owner: owner.clone(),
        value_type,
        multiplicity,
        presence: if field.optional {
            Presence::Optional
        } else {
            Presence::Required
        },
        subsets: Vec::new(),
        redefines: None,
        position,
    }
}

fn operation_record(
    model: &Model<'_>,
    index: usize,
    operation: &ObjectOperationForm,
    context: &Context<'_>,
    scalars: &mut Vec<DomainPackageRecord>,
) -> Result<OperationMemberRecord, Vec<AssemblyError>> {
    let identity = context.identity;
    let object = &model.objects[index];
    let owner = model.type_key(identity, index);
    let key = member_key(identity, &object.name.name, &operation.name.name);
    let mut errors = Vec::new();
    let mut parameters = Vec::new();
    for parameter in &operation.parameters {
        let site = format!("{}-{}", operation.name.name, parameter.name.name);
        match value_type(
            model,
            context,
            &object.name.name,
            &site,
            &parameter.value_type,
            scalars,
            TypePosition::Input,
        ) {
            Ok((value_type, multiplicity)) => parameters.push(OperationParameterRecord {
                key: member_key(
                    identity,
                    &format!("{}/{}", object.name.name, operation.name.name),
                    &parameter.name.name,
                ),
                value_type,
                multiplicity,
                presence: filament_exact::Presence::Required,
            }),
            Err(error) => errors.push(error),
        }
    }
    let result = match &operation.result {
        None => None,
        Some(form) => {
            let site = format!("{}-result", operation.name.name);
            match value_type(
                model,
                context,
                &object.name.name,
                &site,
                form,
                scalars,
                TypePosition::Result,
            ) {
                Ok((value_type, multiplicity)) => Some(OperationResult {
                    value_type,
                    multiplicity,
                }),
                Err(error) => {
                    errors.push(error);
                    None
                }
            }
        }
    };
    if !errors.is_empty() {
        return Err(errors);
    }
    let redefines = operation.redefines.as_ref().and_then(|redefines| {
        let declaring = model.named(&redefines.declaring.name)?;
        let located = model.operation(declaring, &redefines.member.name)?;
        Some(member_key(
            identity,
            &model.objects[located.owner].name.name,
            &redefines.member.name,
        ))
    });
    Ok(OperationMemberRecord {
        key,
        owner,
        parameters,
        result,
        effect: effect(model, index, operation, identity),
        requires: Vec::new(),
        ensures: Vec::new(),
        has_body: false,
        redefines,
    })
}

/// The operation's frame as an `OperationEffect` (FR-154).
fn effect(
    model: &Model<'_>,
    index: usize,
    operation: &ObjectOperationForm,
    identity: &str,
) -> OperationEffect {
    let field_key = |object: usize, name: &str| {
        model
            .field(object, name)
            .map(|located| member_key(identity, &model.objects[located.owner].name.name, name))
    };
    let parameters: BTreeSet<&str> = operation
        .parameters
        .iter()
        .map(|parameter| parameter.name.name.as_str())
        .collect();
    let mut effect = OperationEffect::default();
    for entry in &operation.frame {
        match entry {
            FrameEntryForm::ModifiesReceiver { field } => {
                effect
                    .receiver_modifies
                    .extend(field_key(index, &field.name));
            }
            FrameEntryForm::ModifiesField { field } => {
                effect.modifies.extend(field_key(index, &field.name));
            }
            FrameEntryForm::ModifiesTypeField { object, field } => {
                if let Some(target) = model.named(&object.name) {
                    effect.modifies.extend(field_key(target, &field.name));
                }
            }
            FrameEntryForm::Creates(object) => {
                if let Some(target) = model.named(&object.name) {
                    effect.creates.push(model.type_key(identity, target));
                }
            }
            FrameEntryForm::DeletesReceiver(_) => effect.deletes_receiver = true,
            FrameEntryForm::Deletes(name) => {
                if parameters.contains(name.name.as_str()) {
                    effect.deletes_arguments.push(name.name.clone());
                } else if let Some(target) = model.named(&name.name) {
                    effect.deletes.push(model.type_key(identity, target));
                }
            }
        }
    }
    effect
}

/// No names: a field, parameter or result of a source object type names no
/// declaration the build does not resolve itself. Types resolve under the
/// build's bounds and storage.
struct NoNames<'a>(Exact<'a>);

impl TypeNames for NoNames<'_> {
    fn exact(&self) -> Exact<'_> {
        self.0
    }

    fn named_types(&self, _name: &str) -> &[filament_exact::ValueType] {
        &[]
    }

    fn object_type_named(&self, _name: &str) -> Option<filament_exact::EffectiveId> {
        None
    }

    fn unit_named(&self, _name: &str) -> Option<filament_exact::UnitId> {
        None
    }
}

#[derive(Clone, Copy)]
enum TypePosition {
    Input,
    Result,
}

/// The package value type of `form` and the multiplicity it gives its member
/// (a collection type's bounds), adding the scalar record a bounded type
/// needs under an artifact name no source name can spell.
fn value_type(
    model: &Model<'_>,
    context: &Context<'_>,
    owner: &str,
    site: &str,
    form: &TypeForm,
    scalars: &mut Vec<DomainPackageRecord>,
    position: TypePosition,
) -> Result<(ValueTypeRef, Multiplicity), AssemblyError> {
    // The collection levels are followed down in a loop (FR-356 Behavior 5:
    // no native recursion per level). A level's shape is checked on the way
    // down, the element type once at the bottom, and each level's bounds on
    // the way back up, innermost first: the order the nested calls refused in.
    // Only the outermost level's multiplicity is the member's.
    let mut levels: Vec<&TypeForm> = Vec::new();
    let mut current = form;
    while matches!(current.head, TypeFormHead::Collection(_)) {
        let [element] = current.arguments.as_slice() else {
            return Err(fault(SourceObjectFault::UnsupportedType, current.span));
        };
        levels.push(current);
        current = element;
    }
    let element = scalar_type(model, context, owner, site, current, scalars, position)?;
    let mut multiplicity = one();
    for level in levels.into_iter().rev() {
        multiplicity = collection_multiplicity(level)?;
    }
    Ok((element, multiplicity))
}

/// The multiplicity a collection `form` gives its member: its kind's order
/// and uniqueness, and its cardinality bounds.
fn collection_multiplicity(form: &TypeForm) -> Result<Multiplicity, AssemblyError> {
    let TypeFormHead::Collection(kind) = &form.head else {
        return Err(fault(SourceObjectFault::UnsupportedType, form.span));
    };
    let bound = |at: usize| {
        form.bounds
            .get(at)
            .and_then(|text| text.parse::<u64>().ok())
    };
    let (lower, upper) = match (bound(0), bound(1)) {
        (Some(lower), Some(upper)) if lower <= upper => (lower, Some(upper)),
        (None, None) if form.bounds.is_empty() => (0, None),
        _ => return Err(fault(SourceObjectFault::UnsupportedType, form.span)),
    };
    Ok(Multiplicity {
        lower,
        upper,
        ordered: matches!(
            kind,
            filament_exact::CollectionKind::Sequence | filament_exact::CollectionKind::OrderedSet
        ),
        unique: matches!(
            kind,
            filament_exact::CollectionKind::Set | filament_exact::CollectionKind::OrderedSet
        ),
    })
}

/// The package value type of a single-valued `form`.
fn scalar_type(
    model: &Model<'_>,
    context: &Context<'_>,
    owner: &str,
    site: &str,
    form: &TypeForm,
    scalars: &mut Vec<DomainPackageRecord>,
    position: TypePosition,
) -> Result<ValueTypeRef, AssemblyError> {
    let identity = context.identity;
    let unsupported = || fault(SourceObjectFault::UnsupportedType, form.span);
    let stopped = |stop| AssemblyError {
        cause: AssemblyCause::Stopped(stop),
        span: form.span,
    };
    match &form.head {
        TypeFormHead::Builtin(BuiltinType::Boolean) => {
            Ok(ValueTypeRef::Native(NativeValueType::Boolean))
        }
        TypeFormHead::Builtin(BuiltinType::Integer) => {
            Ok(ValueTypeRef::Native(NativeValueType::Integer))
        }
        TypeFormHead::Builtin(BuiltinType::Clock) => Ok(ValueTypeRef::Clock),
        TypeFormHead::Builtin(BuiltinType::Reference) => {
            let [target] = form.arguments.as_slice() else {
                return Err(unsupported());
            };
            if super::type_form::is_clock_type_form(target) {
                return Ok(ValueTypeRef::Resolved(
                    context
                        .exact
                        .retain(crate::model::clock_reference::clock_reference_type())
                        .map_err(stopped)?,
                ));
            }
            let TypeFormHead::Name(name) = &target.head else {
                return Err(unsupported());
            };
            if name.is_qualified() {
                return match context.foreign_record(&name.name) {
                    Some(DomainPackageRecord::ObjectType(object)) => {
                        Ok(ValueTypeRef::Package(object.key.clone()))
                    }
                    _ => Err(missing(&name.name, target.span)),
                };
            }
            match model.named(&name.name) {
                Some(object) => Ok(ValueTypeRef::Package(model.type_key(identity, object))),
                None => Err(missing(&name.name, target.span)),
            }
        }
        TypeFormHead::Name(name) if name.is_qualified() => match context.foreign_record(&name.name)
        {
            Some(
                record @ (DomainPackageRecord::ScalarType(_)
                | DomainPackageRecord::AliasType(_)
                | DomainPackageRecord::RecordValueType(_)
                | DomainPackageRecord::TupleValueType(_)
                | DomainPackageRecord::Enum(_)),
            ) => Ok(ValueTypeRef::Package(record.key().clone())),
            Some(
                DomainPackageRecord::MapType(_)
                | DomainPackageRecord::OptionType(_)
                | DomainPackageRecord::SequenceType(_),
            ) if matches!(position, TypePosition::Result) => {
                // Model intake cannot type a clock-bearing value in this
                // temporary package. Assembly resolves the authored result
                // against the exact selected package before checking it.
                Ok(ValueTypeRef::Native(NativeValueType::Integer))
            }
            Some(_) => Err(unsupported()),
            None => Err(missing(&name.name, form.span)),
        },
        TypeFormHead::Builtin(BuiltinType::Int | BuiltinType::Text | BuiltinType::Decimal) => {
            let resolved =
                resolve_form(&NoNames(context.exact), form).map_err(|error| AssemblyError {
                    cause: match error.fault {
                        super::type_form::TypeFormFault::Stopped(stop) => {
                            AssemblyCause::Stopped(stop)
                        }
                        fault => AssemblyCause::IllFormedBounds(fault),
                    },
                    span: error.span,
                })?;
            let domain = match resolved {
                filament_exact::ValueType::Int(_) => {
                    let bound = |at: usize| {
                        form.bounds
                            .get(at)
                            .and_then(|text| text.parse::<i128>().ok())
                    };
                    match (bound(0), bound(1)) {
                        (Some(lower), Some(upper)) => ScalarValueDomain::Integer { lower, upper },
                        _ => return Err(unsupported()),
                    }
                }
                filament_exact::ValueType::Text(text) => ScalarValueDomain::Text(text),
                filament_exact::ValueType::Decimal(ref decimal) => {
                    let exact = context.exact;
                    let copy = decimal
                        .checked_copy(exact.bounds(), exact.storage())
                        .map_err(stopped)?;
                    ScalarValueDomain::Decimal(exact.retain(copy).map_err(stopped)?)
                }
                _ => return Err(unsupported()),
            };
            let key = node_key(identity, &format!("{owner}-{site}-type"));
            scalars.push(DomainPackageRecord::ScalarType(ScalarTypeRecord {
                key: key.clone(),
                domain,
            }));
            Ok(ValueTypeRef::Package(key))
        }
        // The synthetic package is admitted before the unit's complete type
        // namespace exists. `assemble` replaces this temporary model view
        // with the type resolved from the original form once enums,
        // composites, aliases and units have been bound. Keep a simple
        // placeholder here so the model's structural checks can run first.
        _ => Ok(ValueTypeRef::Native(NativeValueType::Integer)),
    }
}

/// One parameter of an operation a source object type declares, as a checked
/// package's source-object identity row states it.
#[derive(Clone, Debug)]
pub struct SourceRowParameter {
    /// The parameter's name.
    pub name: String,
    /// Whether the parameter may be absent at a call site.
    pub optional: bool,
    /// How many values the parameter takes.
    pub multiplicity: Multiplicity,
    /// The type of one value of the parameter.
    pub value_type: ValueTypeRef,
}

impl SourceRowParameter {
    /// A parameter of the declared type `declared`, held as S3 holds a source
    /// member: one outer collection is the multiplicity, and a reference
    /// element names its object type.
    ///
    /// # Errors
    ///
    /// The stop of copying the declared type under `bounds` and `storage`.
    #[implements("FR-740-AC-6")]
    pub fn declared(
        name: String,
        optional: bool,
        declared: &filament_exact::ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let (value_type, multiplicity) =
            source_member_type(declared, super::exact_ops::Exact::new(bounds, storage))?;
        Ok(Self {
            name,
            optional,
            multiplicity,
            value_type,
        })
    }
}

/// One data field a source object type declares itself, as a checked
/// package's source-object identity row states it.
#[derive(Clone, Debug)]
pub struct SourceRowField {
    /// The field's name.
    pub name: String,
    /// Whether every object carries the field.
    pub presence: Presence,
    /// How many values the field holds.
    pub multiplicity: Multiplicity,
    /// The type of one value of the field.
    pub value_type: ValueTypeRef,
}

impl SourceRowField {
    /// A field of the declared type `declared`, held as S3 holds a source
    /// member: one outer collection is the multiplicity, and a reference
    /// element names its object type.
    ///
    /// # Errors
    ///
    /// The stop of copying the declared type under `bounds` and `storage`.
    pub fn declared(
        name: String,
        presence: Presence,
        declared: &filament_exact::ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let (value_type, multiplicity) =
            source_member_type(declared, super::exact_ops::Exact::new(bounds, storage))?;
        Ok(Self {
            name,
            presence,
            multiplicity,
            value_type,
        })
    }

    /// A single-valued clock field, which S3 records with the clock type.
    #[must_use]
    pub fn clock(name: String, presence: Presence) -> Self {
        Self {
            name,
            presence,
            multiplicity: Multiplicity::one(),
            value_type: ValueTypeRef::Clock,
        }
    }
}

/// One operation a source object type declares itself, as a checked
/// package's source-object identity row states it.
#[derive(Clone, Debug)]
pub struct SourceRowOperation {
    /// The operation's name.
    pub name: String,
    /// The operation's parameters, in declaration order.
    pub parameters: Vec<SourceRowParameter>,
    /// The operation's admitted source-declaration effect frame.
    pub effect: OperationEffect,
}

/// One source object type, as a checked package's source-object identity row
/// states it. The row also carries the type's identity fields, and not an
/// operation result; the rebuilt source package holds the types, supertypes,
/// direct fields, populations, operations and parameters, including each
/// operation's joined effect, whose frame names those fields.
#[derive(Clone, Debug)]
pub struct SourceRowObject {
    /// The type's name.
    pub name: String,
    /// Whether the type is abstract.
    pub abstract_type: bool,
    /// The names of the type's direct supertypes, in source order.
    pub supertypes: Vec<String>,
    /// The data fields the type declares itself, in source order.
    pub fields: Vec<SourceRowField>,
    /// The populations the type declares itself, in source order.
    pub populations: Vec<SourceRowPopulation>,
    /// The operations the type declares itself.
    pub operations: Vec<SourceRowOperation>,
}

/// One population a source object type declares itself, as a checked
/// package's source-object identity row states it.
#[derive(Clone, Debug)]
pub struct SourceRowPopulation {
    /// The population's name.
    pub name: String,
    /// Whether the population is declared `symmetric`.
    pub symmetric: bool,
}

/// The synthetic source package the source-object rows of one declaring unit
/// describe, under `identity` ([`source_identity`]): an object type per row
/// and an operation per row operation, each parameter typed by its read value
/// type, and a field member per direct field, so an operation effect that
/// writes a field names a declared member. It is what a reader that holds no
/// source text rebuilds in place of the package S3 built: the same
/// declaration keys, so the declarations a package's `probabilistic` nodes
/// name join to it as they join to S3's. A population holds the type that
/// declares it, with a closed extent, as in S3's package. It holds no
/// operation result.
#[must_use]
#[implements("FR-740-AC-6")]
#[implements("FR-940-AC-39")]
pub fn package_of_source_rows(identity: &str, objects: &[SourceRowObject]) -> DomainPackage {
    match package_of_source_rows_with_funding(identity, objects, &mut OrdinarySourceRows) {
        Ok(package) => package,
        Err(never) => match never {},
    }
}

/// Admission at the existing source-row constructor's actual copy boundaries.
/// This capability owns no facts, verdict, allowance or backing ledger.
pub trait SourceRowFunding {
    /// The caller's original stop.
    type Error;
    /// Admit the next source-row traversal step before performing it.
    fn step(&mut self) -> Result<(), Self::Error>;
    /// Admit copying the supplied text pieces before joining them.
    fn text(&mut self, pieces: &[&str]) -> Result<(), Self::Error>;
    /// Admit constructing a key from the supplied identity and path.
    fn key(&mut self, identity: &str, path: &[&str]) -> Result<(), Self::Error>;
    /// Admit copying the supplied value-type reference.
    fn value_type(&mut self, value: &ValueTypeRef) -> Result<(), Self::Error>;
    /// Admit copying the supplied operation effect.
    fn effect(&mut self, value: &OperationEffect) -> Result<(), Self::Error>;
    /// Admit growing the supplied output vector before appending a row.
    fn room<T>(&mut self, values: &mut Vec<T>) -> Result<(), Self::Error>;
}

struct OrdinarySourceRows;
impl SourceRowFunding for OrdinarySourceRows {
    type Error = core::convert::Infallible;
    #[implements("FR-940-AC-77")]
    fn step(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-940-AC-77")]
    fn text(&mut self, _pieces: &[&str]) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-940-AC-77")]
    fn key(&mut self, _identity: &str, _path: &[&str]) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-940-AC-77")]
    fn value_type(&mut self, _value: &ValueTypeRef) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-940-AC-77")]
    fn effect(&mut self, _value: &OperationEffect) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-940-AC-77")]
    fn room<T>(&mut self, _values: &mut Vec<T>) -> Result<(), Self::Error> {
        Ok(())
    }
}

/// The original package builder, borrowing admission before each actual row
/// traversal, owned copy and output growth. Its ordinary entry has the same
/// native allocator contract; a funded caller retains its original stop.
#[implements("FR-740-AC-6", "FR-940-AC-39", "FR-940-AC-67", "FR-940-AC-77")]
pub fn package_of_source_rows_with_funding<F: SourceRowFunding>(
    identity: &str,
    objects: &[SourceRowObject],
    funding: &mut F,
) -> Result<DomainPackage, F::Error> {
    let mut records = Vec::new();
    for object in objects {
        funding.step()?;
        funding.key(identity, &[&object.name])?;
        let owner = node_key(identity, &object.name);
        let mut supertypes = Vec::new();
        for supertype in &object.supertypes {
            funding.step()?;
            funding.key(identity, &[supertype])?;
            funding.room(&mut supertypes)?;
            supertypes.push(node_key(identity, supertype));
        }
        funding.key(&owner.package, &[&object.name])?;
        funding.room(&mut records)?;
        records.push(DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: owner.clone(),
            interface_features: None,
            abstract_type: object.abstract_type,
            supertypes,
        }));
        for (position, field) in object.fields.iter().enumerate() {
            funding.step()?;
            funding.key(identity, &[&object.name, &field.name])?;
            funding.key(&owner.package, &[&object.name])?;
            funding.value_type(&field.value_type)?;
            funding.room(&mut records)?;
            records.push(DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: member_key(identity, &object.name, &field.name),
                owner: owner.clone(),
                value_type: field.value_type.clone(),
                multiplicity: field.multiplicity,
                presence: field.presence,
                subsets: Vec::new(),
                redefines: None,
                position,
            }));
        }
        for population in &object.populations {
            funding.step()?;
            funding.key(identity, &[&population.name])?;
            funding.key(&owner.package, &[&object.name])?;
            let mut member_types = Vec::new();
            funding.room(&mut member_types)?;
            member_types.push(owner.clone());
            funding.room(&mut records)?;
            records.push(DomainPackageRecord::Population(PopulationRecord {
                key: node_key(identity, &population.name),
                member_types,
                extent: Extent::Closed,
                symmetric: population.symmetric,
            }));
        }
        for operation in &object.operations {
            funding.step()?;
            funding.text(&[&object.name, "/", &operation.name])?;
            let site = format!("{}/{}", object.name, operation.name);
            let mut parameters = Vec::new();
            for parameter in &operation.parameters {
                funding.step()?;
                funding.key(identity, &[&site, &parameter.name])?;
                funding.value_type(&parameter.value_type)?;
                funding.room(&mut parameters)?;
                parameters.push(OperationParameterRecord {
                    key: member_key(identity, &site, &parameter.name),
                    value_type: parameter.value_type.clone(),
                    multiplicity: parameter.multiplicity,
                    presence: if parameter.optional {
                        Presence::Optional
                    } else {
                        Presence::Required
                    },
                });
            }
            funding.key(identity, &[&object.name, &operation.name])?;
            funding.key(&owner.package, &[&object.name])?;
            funding.effect(&operation.effect)?;
            funding.room(&mut records)?;
            records.push(DomainPackageRecord::OperationMember(
                OperationMemberRecord {
                    key: member_key(identity, &object.name, &operation.name),
                    owner: owner.clone(),
                    parameters,
                    result: None,
                    effect: operation.effect.clone(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    has_body: false,
                    redefines: None,
                },
            ));
        }
    }
    funding.step()?;
    funding.text(&[identity])?;
    Ok(DomainPackage::new(
        DomainPackageRef {
            identity: identity.to_owned(),
        },
        records,
    ))
}

/// The identity of the source package of the declaring unit at `position`
/// among the units of the package `package_name` that declare an object type
/// (FR-569): `source/<package>` for the first and `source/<package>/<n>` for
/// the unit at position `n`.
#[must_use]
pub fn source_identity(package_name: &str, position: usize) -> String {
    if position == 0 {
        format!("source/{package_name}")
    } else {
        format!("source/{package_name}/{position}")
    }
}

/// The structural node key of the object type `object` the unit of the
/// package `package_name` declares: the key a `probabilistic` node names it
/// by, minted under `bounds` and `storage`. `None` when `object` is no
/// artifact id.
///
/// # Errors
///
/// Any other kernel stop of minting the key.
pub fn source_type_node_key(
    package_name: &str,
    object: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<filament_exact::NodeKey>, filament_exact::Stop> {
    match crate::value::node_path::source_object_node_key(package_name, object, bounds, storage) {
        Ok(key) => Ok(Some(key)),
        Err(filament_exact::Stop::Semantic(filament_exact::SemanticStop::NodeKey(_))) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// Builds the source object's assembly error at its declaration span.
fn fault(fault: SourceObjectFault, span: Span) -> AssemblyError {
    AssemblyError {
        cause: AssemblyCause::SourceObject(fault),
        span,
    }
}

#[cfg(test)]
mod stack_safe_source_model_value_type_tests {
    use super::*;
    use crate::small_stack::on_small_stack;
    use filament_exact::CollectionKind;
    use ix_trace_rs::trace;

    const SPAN: Span = Span { start: 0, end: 0 };

    /// The old recursive `value_type`.
    fn value_type_recursive(
        model: &Model<'_>,
        context: &Context<'_>,
        owner: &str,
        site: &str,
        form: &TypeForm,
        scalars: &mut Vec<DomainPackageRecord>,
    ) -> Result<(ValueTypeRef, Multiplicity), AssemblyError> {
        if let TypeFormHead::Collection(kind) = &form.head {
            let unsupported = || fault(SourceObjectFault::UnsupportedType, form.span);
            let [element] = form.arguments.as_slice() else {
                return Err(unsupported());
            };
            let (element, _) = value_type_recursive(model, context, owner, site, element, scalars)?;
            let bound = |at: usize| {
                form.bounds
                    .get(at)
                    .and_then(|text| text.parse::<u64>().ok())
            };
            let (lower, upper) = match (bound(0), bound(1)) {
                (Some(lower), Some(upper)) if lower <= upper => (lower, Some(upper)),
                (None, None) if form.bounds.is_empty() => (0, None),
                _ => return Err(unsupported()),
            };
            return Ok((
                element,
                Multiplicity {
                    lower,
                    upper,
                    ordered: matches!(
                        kind,
                        filament_exact::CollectionKind::Sequence
                            | filament_exact::CollectionKind::OrderedSet
                    ),
                    unique: matches!(
                        kind,
                        filament_exact::CollectionKind::Set
                            | filament_exact::CollectionKind::OrderedSet
                    ),
                },
            ));
        }
        scalar_type(model, context, owner, site, form, scalars, TypePosition::Input)
            .map(|ty| (ty, one()))
    }

    fn collection(kind: CollectionKind, bounds: &[&str], element: TypeForm) -> TypeForm {
        TypeForm::new(TypeFormHead::Collection(kind), SPAN)
            .with_arguments(vec![element])
            .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
    }

    fn leaf(head: BuiltinType, bounds: &[&str]) -> TypeForm {
        TypeForm::builtin(head, SPAN)
            .with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect())
    }

    /// Run `body` with an empty source model: no object types and no foreign
    /// packages, so only the collection levels and the leaf decide.
    fn with_model<T>(body: impl FnOnce(&Model<'_>, &Context<'_>) -> T) -> T {
        let model = Model {
            objects: &[],
            by_name: BTreeMap::new(),
            supertypes: Vec::new(),
            ancestors: Vec::new(),
        };
        let declared = BTreeSet::new();
        let context = Context {
            identity: "m",
            declared_types: &declared,
            foreign: &[],
            exact: crate::check::test_exact::exact(),
        };
        body(&model, &context)
    }

    /// Every form of up to four collection levels (kinds, good and bad bounds,
    /// and a level with two arguments) over a scalar, a refused scalar and a
    /// bounded `Int` that adds a scalar record.
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_source_model_value_type_matches_recursive() {
        let mut forms = vec![
            leaf(BuiltinType::Boolean, &[]),
            leaf(BuiltinType::Clock, &[]),
            leaf(BuiltinType::Int, &["0", "9"]),
            TypeForm::name("Missing", SPAN),
        ];
        let mut level = forms.clone();
        for _ in 0..4 {
            let mut next = Vec::new();
            for inner in &level {
                for kind in [CollectionKind::Sequence, CollectionKind::Set] {
                    for bounds in [&[][..], &["0", "3"], &["5", "2"], &["x"]] {
                        next.push(collection(kind, bounds, inner.clone()));
                    }
                }
                next.push(
                    TypeForm::new(TypeFormHead::Collection(CollectionKind::Bag), SPAN)
                        .with_arguments(vec![inner.clone(), inner.clone()]),
                );
            }
            forms.extend(next.iter().cloned());
            level = next;
        }
        let (mut accepted, mut refused) = (0, 0);
        with_model(|model, context| {
            for form in &forms {
                let (mut new_scalars, mut old_scalars) = (Vec::new(), Vec::new());
                let new = format!(
                    "{:?}",
                    value_type(model, context, "O", "f", form, &mut new_scalars, TypePosition::Input)
                );
                let old = format!(
                    "{:?}",
                    value_type_recursive(model, context, "O", "f", form, &mut old_scalars)
                );
                assert_eq!(new, old, "{form:?}");
                assert_eq!(
                    format!("{new_scalars:?}"),
                    format!("{old_scalars:?}"),
                    "{form:?}"
                );
                if new.starts_with("Ok") {
                    accepted += 1;
                } else {
                    refused += 1;
                }
            }
        });
        assert!(accepted > 100 && refused > 100, "{accepted} {refused}");
    }

    /// A 100,000-deep collection form on 512 KiB: the member's multiplicity is
    /// the outermost level's, its type the innermost scalar.
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_source_model_value_type_deep() {
        on_small_stack(|| {
            let form = (0..100_000).fold(leaf(BuiltinType::Boolean, &[]), |inner, _| {
                collection(CollectionKind::Sequence, &[], inner)
            });
            let (element, multiplicity) = with_model(|model, context| {
                value_type(model, context, "O", "f", &form, &mut Vec::new(), TypePosition::Input)
                    .expect("a deep collection form resolves")
            });
            assert_eq!(element, ValueTypeRef::Native(NativeValueType::Boolean));
            assert_eq!(
                multiplicity,
                Multiplicity {
                    lower: 0,
                    upper: None,
                    ordered: true,
                    unique: false
                }
            );
        });
    }
}
