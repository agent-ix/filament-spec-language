// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free admission of a plan's original checked package metadata.

use std::alloc::Layout;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::mem::size_of;

use filament_checked::construct;
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::{OperationDeclaration, OperationTable};
use filament_checked::model::plan::{CheckedPlan, PlanOperation, PlanPopulation};
use filament_checked::model::probabilistic::CheckedProbabilisticModel;
use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_exact::{
    compare_bytes_with_funding, CollectionKind, EffectiveId, EnumShape, IdentityCopyError, Integer,
    NodeKey, Presence, ValueFundingError, ValueFundingRequest, ValueType,
};
use filament_semantic_value::declaration::{
    AdmissionWorkError, CompositeShape, EnvironmentFailure, FieldDeclaration, TypeEnvironment,
};
use filament_semantic_value::enumeration::EnumMemberIndex;
use ix_trace_rs::implements;

use crate::model::domain_package::{DomainPackageRecord, OperationMemberRecord, PopulationRecord};
use crate::model::intake::{member_identity_name, type_identity_segment};
use crate::model::normalize::EffectiveView;
use crate::model::state::StateField;

/// An inconsistency or semantic stop while admitting original plan metadata.
#[derive(Debug)]
pub enum PackagePlanAdmissionFailure {
    /// The authentic declarations do not agree at this plan binding.
    Malformed(&'static str),
    /// The original world lookup refused.
    Environment(EnvironmentFailure),
    /// The model's original prepared field product could not be borrowed.
    FieldProduct(crate::model::observation::AdmissionFailure),
}

impl PackagePlanAdmissionFailure {
    /// The checked plan component whose original admission refused.
    #[implements("FR-1012-AC-18", "FR-1013-AC-2")]
    pub fn site(&self) -> &'static str {
        match self {
            Self::Malformed(component) => component,
            Self::Environment(_) => "the plan type environment refused the binding",
            Self::FieldProduct(_) => "the original model field product is unavailable",
        }
    }
}

enum Stop<E> {
    Funding(ValueFundingError<E>),
    Admission(PackagePlanAdmissionFailure),
}

impl<E> From<ValueFundingError<E>> for Stop<E> {
    fn from(original: ValueFundingError<E>) -> Self {
        Self::Funding(original)
    }
}

impl<E> From<AdmissionWorkError<E>> for Stop<E> {
    fn from(original: AdmissionWorkError<E>) -> Self {
        match original {
            AdmissionWorkError::Caller(original) => IdentityCopyError::Policy(original).into(),
            AdmissionWorkError::Environment(original) => {
                Self::Admission(PackagePlanAdmissionFailure::Environment(original))
            }
        }
    }
}

fn malformed<E>(fact: &'static str) -> Stop<E> {
    Stop::Admission(PackagePlanAdmissionFailure::Malformed(fact))
}

struct Admission<'a, E> {
    fund: &'a mut dyn FnMut(ValueFundingRequest) -> Result<(), E>,
}

impl<E> Admission<'_, E> {
    fn charge(&mut self, event: ValueFundingRequest) -> Result<(), ValueFundingError<E>> {
        (self.fund)(event).map_err(IdentityCopyError::Policy)
    }

    fn work(&mut self, units: usize) -> Result<(), ValueFundingError<E>> {
        let units = u64::try_from(units).map_err(|_| IdentityCopyError::Capacity {
            requested: usize::MAX,
        })?;
        self.charge(ValueFundingRequest::Work { units })
    }

    fn order(&mut self, left: &str, right: &str) -> Result<Ordering, ValueFundingError<E>> {
        compare_bytes_with_funding(left.as_bytes(), right.as_bytes(), &mut self.fund)
    }

    #[implements("FR-226-AC-13")]
    fn text(&mut self, source: &str) -> Result<String, ValueFundingError<E>> {
        let bytes = source.len();
        self.work(bytes)?;
        self.charge(ValueFundingRequest::InitializePayload {
            retention: filament_exact::ValueRetention::Kept,
            initialized_bytes: bytes,
        })?;
        let mut result = String::new();
        if bytes != 0 {
            self.charge(ValueFundingRequest::Reserve { bytes })?;
            result
                .try_reserve_exact(bytes)
                .map_err(|_| IdentityCopyError::Allocation { requested: bytes })?;
            result.push_str(source);
        }
        Ok(result)
    }

    fn key(&mut self, source: &DeclarationKey) -> Result<DeclarationKey, ValueFundingError<E>> {
        Ok(DeclarationKey {
            package: self.text(&source.package)?,
            node: self.text(&source.node)?,
        })
    }

    fn key_order(
        &mut self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<Ordering, ValueFundingError<E>> {
        let package = self.order(&left.package, &right.package)?;
        if package.is_eq() {
            self.order(&left.node, &right.node)
        } else {
            Ok(package)
        }
    }

    fn node(&mut self, source: &NodeKey) -> Result<NodeKey, ValueFundingError<E>> {
        self.work(1)?;
        Ok(source.clone())
    }

    #[implements("FR-226-AC-13")]
    fn push<T>(&mut self, items: &mut Vec<T>, item: T) -> Result<(), ValueFundingError<E>> {
        self.charge(ValueFundingRequest::InitializePayload {
            retention: filament_exact::ValueRetention::Kept,
            initialized_bytes: size_of::<T>(),
        })?;
        if items.len() == items.capacity() {
            let next = items
                .len()
                .checked_add(1)
                .ok_or(IdentityCopyError::Capacity {
                    requested: usize::MAX,
                })?;
            let requested = Layout::array::<T>(next)
                .map_err(|_| IdentityCopyError::Capacity {
                    requested: usize::MAX,
                })?
                .size();
            self.charge(ValueFundingRequest::Reserve { bytes: requested })?;
            items
                .try_reserve_exact(1)
                .map_err(|_| IdentityCopyError::Allocation { requested })?;
        }
        items.push(item);
        Ok(())
    }

    fn original_fields(
        &mut self,
        model: &crate::model::state::StateModel,
        key: &DeclarationKey,
    ) -> Result<std::sync::Arc<Vec<StateField>>, Stop<E>> {
        model.prepared_fields_with_funding(key, &mut self.fund)
            .map_err(IdentityCopyError::Policy)?
            .map_err(|original| Stop::Admission(PackagePlanAdmissionFailure::FieldProduct(original)))?
            .ok_or_else(|| malformed("original-plan-field-product"))
    }

    #[implements("FR-226-AC-13")]
    fn snapshot_bindings(
        &mut self,
        original: Vec<(EffectiveId, NodeKey)>,
    ) -> Result<BTreeMap<EffectiveId, NodeKey>, ValueFundingError<E>> {
        // Include the entry and tree overhead on the same storage owner used
        // for the other source and package maps. This payment is not an
        // allocation receipt. An allocator failure inside std BTreeMap aborts.
        let bytes_per_entry = size_of::<(EffectiveId, NodeKey)>().max(256);
        original.len().checked_mul(bytes_per_entry).ok_or(IdentityCopyError::Capacity {
            requested: usize::MAX,
        })?;
        let mut bindings = BTreeMap::new();
        for (identity, record) in original {
            self.work(1)?;
            for existing in bindings.keys() {
                identity.compare_with_funding(existing, &mut self.fund)?;
            }
            self.charge(ValueFundingRequest::InitializePayload {
                retention: filament_exact::ValueRetention::Kept,
                initialized_bytes: bytes_per_entry,
            })?;
            // The original key and value were fallibly retained by state().
            self.work(0)?;
            bindings.insert(identity, record);
        }
        Ok(bindings)
    }

    fn declaration<'m>(
        &mut self,
        view: &'m EffectiveView,
        key: &DeclarationKey,
    ) -> Result<&'m EffectiveId, Stop<E>> {
        for (declared, identity) in view.type_identities() {
            self.work(1)?;
            if self.key_order(declared, key)?.is_eq() {
                return Ok(identity);
            }
        }
        Err(malformed("model-type-declaration"))
    }

    fn field<'m>(
        &mut self,
        fields: &'m [FieldDeclaration],
        name: &'static str,
        presence: Presence,
    ) -> Result<&'m ValueType, Stop<E>> {
        for field in fields {
            self.work(1)?;
            if self.order(field.name(), name)?.is_eq() {
                if field.presence() == presence {
                    return Ok(field.value_type());
                }
                break;
            }
        }
        Err(malformed(name))
    }

    fn record<'m>(
        &mut self,
        types: &'m TypeEnvironment,
        ty: &'m ValueType,
    ) -> Result<(&'m NodeKey, &'m [FieldDeclaration]), Stop<E>> {
        let ValueType::Composite(key) = ty else {
            return Err(malformed("record-type"));
        };
        let declaration = types
            .composite_with_funding(key, &mut self.fund)?
            .ok_or_else(|| malformed("record-declaration"))?;
        let CompositeShape::Record(fields) = declaration.shape() else {
            return Err(malformed("record-shape"));
        };
        Ok((key, fields))
    }

    fn layout(
        &mut self,
        fields: &[FieldDeclaration],
        mut expected: impl Iterator<Item = &'static str>,
    ) -> Result<(), Stop<E>> {
        for field in fields {
            self.work(1)?;
            let name = expected
                .next()
                .ok_or_else(|| malformed("plan-field-cardinality"))?;
            if !self.order(field.name(), name)?.is_eq() {
                return Err(malformed("plan-field-order"));
            }
        }
        if expected.next().is_some() {
            return Err(malformed("plan-field-cardinality"));
        }
        Ok(())
    }

    fn same_type(
        &mut self,
        left: &ValueType,
        right: &ValueType,
        fact: &'static str,
    ) -> Result<(), Stop<E>> {
        if left.same_with_funding(right, &mut self.fund)? {
            Ok(())
        } else {
            Err(malformed(fact))
        }
    }
}

fn sequence<E>(ty: &ValueType) -> Result<&ValueType, Stop<E>> {
    match ty {
        ValueType::Collection(collection)
            if collection.kind() == CollectionKind::Sequence && collection.bound().is_none() =>
        {
            Ok(collection.element())
        }
        _ => Err(malformed("plan-sequence")),
    }
}

type Operation<'a> = (
    &'a OperationMemberRecord,
    &'a EffectiveId,
    &'a OperationDeclaration,
);

impl<E> Admission<'_, E> {
    fn operations<'m>(
        &mut self,
        view: &'m EffectiveView,
        table: &'m OperationTable,
    ) -> Result<Vec<Operation<'m>>, Stop<E>> {
        let mut operations: Vec<Operation<'m>> = Vec::new();
        for record in &view.domain_package().records {
            self.work(1)?;
            let DomainPackageRecord::OperationMember(record) = record else {
                continue;
            };
            if !view.model_index().is_object_type(&record.owner) {
                continue;
            }
            let owner = self.declaration(view, &record.owner)?;
            let name = member_identity_name(&record.owner.node, &record.key.node)
                .ok_or_else(|| malformed("operation-identity"))?;
            let owner_key = owner.try_clone_with_funding(&mut self.fund)?;
            let mut found = None;
            for declaration in table.declared_by(owner_key) {
                self.work(1)?;
                if self.order(name, declaration.name())?.is_eq()
                    && found.replace(declaration).is_some()
                {
                    return Err(malformed("ambiguous-operation"));
                }
            }
            let declaration = found.ok_or_else(|| malformed("operation-signature"))?;
            for (previous, _, _) in &operations {
                if self.key_order(&previous.key, &record.key)?.is_eq() {
                    return Err(malformed("ambiguous-operation"));
                }
            }
            self.operation_signature(record, declaration)?;
            self.push(&mut operations, (record, owner, declaration))?;
        }
        Ok(operations)
    }

    fn operation_signature(
        &mut self,
        original: &OperationMemberRecord,
        declaration: &OperationDeclaration,
    ) -> Result<(), Stop<E>> {
        if !declaration.effect().creates.is_empty()
            || original.result.is_some()
                != (declaration.result().is_some() || declaration.clock_result())
        {
            return Err(malformed("operation-signature"));
        }
        let mut data = declaration.parameters().iter().enumerate();
        let mut clocks = declaration.clock_parameters().iter().peekable();
        for (position, parameter) in original.parameters.iter().enumerate() {
            self.work(1)?;
            let original_name = member_identity_name(&original.key.node, &parameter.key.node)
                .ok_or_else(|| malformed("parameter-identity"))?;
            if clocks.peek().is_some_and(|clock| clock.0 == position) {
                let (_, name) = clocks.next().ok_or_else(|| malformed("clock-parameter"))?;
                if !self.order(name, original_name)?.is_eq() {
                    return Err(malformed("clock-parameter"));
                }
                continue;
            }
            let Some((index, (name, ty))) = data.next() else {
                return Err(malformed("operation-arity"));
            };
            if !self.order(name, original_name)?.is_eq()
                || parameter.presence != Presence::Required
                || declaration.parameter_is_optional(index)
                || !super::carried(ty)
            {
                return Err(malformed("operation-parameter"));
            }
        }
        if data.next().is_some() || clocks.next().is_some() {
            return Err(malformed("operation-arity"));
        }
        Ok(())
    }

    fn validate_enum(
        &mut self,
        shape: &EnumShape,
        members: &EnumMemberIndex,
        operations: &[Operation<'_>],
    ) -> Result<(), Stop<E>> {
        if shape.is_ordered() {
            return Err(malformed("operation-enum-order"));
        }
        let mut declaration: Option<&NodeKey> = None;
        let mut previous = None;
        let mut count = 0;
        let mut total = 0;
        for (rank, variant) in shape.variants().enumerate() {
            self.work(1)?;
            let member = members
                .resolve_with_funding(variant, &mut self.fund)?
                .ok_or_else(|| malformed("operation-enum-member"))?;
            if member.is_ordered()
                || member.position() != rank
                || !self.order(member.case(), variant.case())?.is_eq()
                || member.declaration_members().get(rank).is_none()
            {
                return Err(malformed("operation-enum-member"));
            }
            if let Some(key) = declaration {
                if !key
                    .compare_with_funding(member.declaration_ref(), &mut self.fund)?
                    .is_eq()
                {
                    return Err(malformed("operation-enum-declaration"));
                }
            } else {
                declaration = Some(member.declaration_ref());
                count = member.declaration_members().len();
            }
            if member.declaration_members().len() != count
                || !self
                    .order(&member.declaration_members()[rank], member.case())?
                    .is_eq()
            {
                return Err(malformed("operation-enum-declaration"));
            }
            if let Some(case) = previous {
                if !self.order(case, member.case())?.is_lt() {
                    return Err(malformed("operation-enum-order"));
                }
            }
            let mut matches = false;
            for (_, _, operation) in operations {
                if self.order(member.case(), operation.name())?.is_eq() {
                    matches = true;
                    break;
                }
            }
            if !matches {
                return Err(malformed("operation-enum-member"));
            }
            previous = Some(member.case());
            total += 1;
        }
        if total != count {
            return Err(malformed("operation-enum-cardinality"));
        }
        for (_, _, operation) in operations {
            let mut matches = false;
            for variant in shape.variants() {
                if self.order(operation.name(), variant.case())?.is_eq() {
                    matches = true;
                    break;
                }
            }
            if !matches {
                return Err(malformed("operation-enum-coverage"));
            }
        }
        Ok(())
    }

    #[implements("FR-1012-AC-20")]
    fn receivers(
        &mut self,
        types: &TypeEnvironment,
        step: &[FieldDeclaration],
        operations: &[Operation<'_>],
    ) -> Result<ReceiverShape, Stop<E>> {
        if operations.is_empty() {
            return Ok((None, None, Vec::new()));
        }
        let receiver = self.field(step, "receiver", Presence::Required)?;
        let ValueType::Composite(key) = receiver else {
            return Err(malformed("receiver-union"));
        };
        let declaration = types
            .composite_with_funding(key, &mut self.fund)?
            .ok_or_else(|| malformed("receiver-union"))?;
        let CompositeShape::Union(members) = declaration.shape() else {
            return Err(malformed("receiver-union"));
        };
        let settled = types.union_key(self.node(key)?)
            .ok_or_else(|| malformed("receiver-case-identity"))?;
        let mut cases: Vec<(EffectiveId, String)> = Vec::new();
        for (_, owner, _) in operations {
            self.work(1)?;
            let mut seen = false;
            for (previous, _) in &cases {
                if previous
                    .compare_with_funding(owner, &mut self.fund)?
                    .is_eq()
                {
                    seen = true;
                    break;
                }
            }
            if seen {
                continue;
            }
            let member = members
                .get(cases.len())
                .ok_or_else(|| malformed("receiver-case"))?;
            let [ValueType::Reference(payload)] = member.positions() else {
                return Err(malformed("receiver-payload"));
            };
            let verified = member
                .member()
                .ok_or_else(|| malformed("receiver-case-identity"))?;
            if !payload.compare_with_funding(owner, &mut self.fund)?.is_eq()
                || !verified
                    .declaration()
                    .compare_with_funding(&settled, &mut self.fund)?
                    .is_eq()
            {
                return Err(malformed("receiver-payload"));
            }
            let case = (
                owner.try_clone_with_funding(&mut self.fund)?,
                self.text(member.identifier())?,
            );
            self.push(&mut cases, case)?;
        }
        if cases.len() != members.len() {
            return Err(malformed("receiver-union-cardinality"));
        }
        Ok((
            Some(receiver.try_clone_with_funding(&mut self.fund)?),
            Some(self.node(key)?),
            cases,
        ))
    }

    fn random(
        &mut self,
        model: &CheckedProbabilisticModel,
        operation: &OperationMemberRecord,
        position: usize,
        name: &str,
        ty: &ValueType,
    ) -> Result<bool, Stop<E>> {
        let mut found = false;
        for random in model.random_parameters() {
            self.work(1)?;
            if self
                .key_order(random.operation().key(), &operation.key)?
                .is_eq()
                && random.position() == position
            {
                if found || !self.order(random.parameter(), name)?.is_eq() {
                    return Err(malformed("random-parameter-identity"));
                }
                self.same_type(random.value_type(), ty, "random-parameter-type")?;
                found = true;
            }
        }
        Ok(found)
    }

    fn arguments(
        &mut self,
        arguments: &[FieldDeclaration],
        model: &CheckedProbabilisticModel,
        operations: &[Operation<'_>],
    ) -> Result<(ArgumentFields, bool), Stop<E>> {
        let mut fields: ArgumentFields = Vec::new();
        let mut probabilistic = false;
        for (_, _, operation) in operations {
            self.work(1)?;
            for (name, ty) in operation.parameters() {
                self.work(1)?;
                let mut seen = false;
                for (previous, first) in &fields {
                    if self.order(previous, name)?.is_eq() {
                        self.same_type(first, ty, "argument-type-agreement")?;
                        seen = true;
                        break;
                    }
                }
                if seen {
                    continue;
                }
                let mut required = true;
                for (original, _, candidate) in operations {
                    self.work(1)?;
                    let mut here = false;
                    for (index, (parameter, declared)) in candidate.parameters().iter().enumerate()
                    {
                        if self.order(name, parameter)?.is_eq() {
                            self.same_type(ty, declared, "argument-type-agreement")?;
                            let random = self.random(model, original, index, name, declared)?;
                            probabilistic |= random;
                            here = !random;
                            break;
                        }
                    }
                    required &= here;
                }
                let field = arguments
                    .get(fields.len())
                    .ok_or_else(|| malformed("arguments"))?;
                let presence = if required {
                    Presence::Required
                } else {
                    Presence::Optional
                };
                if field.presence() != presence || !self.order(field.name(), name)?.is_eq() {
                    return Err(malformed("argument-order-or-presence"));
                }
                self.same_type(field.value_type(), ty, "argument-type")?;
                let field = (self.text(name)?, ty.try_clone_with_funding(&mut self.fund)?);
                self.push(&mut fields, field)?;
            }
        }
        if fields.len() != arguments.len() {
            return Err(malformed("argument-cardinality"));
        }
        Ok((fields, probabilistic))
    }

    fn populations<'m>(
        &mut self,
        view: &'m EffectiveView,
    ) -> Result<Vec<&'m PopulationRecord>, Stop<E>> {
        let mut populations: Vec<&PopulationRecord> = Vec::new();
        for record in &view.domain_package().records {
            self.work(1)?;
            let DomainPackageRecord::Population(population) = record else {
                continue;
            };
            let mut position = populations.len();
            for (index, previous) in populations.iter().enumerate() {
                match self.key_order(&population.key, &previous.key)? {
                    Ordering::Less => {
                        position = index;
                        break;
                    }
                    Ordering::Equal => return Err(malformed("ambiguous-population")),
                    Ordering::Greater => {}
                }
            }
            self.push(&mut populations, population)?;
            self.work(populations.len() - position)?;
            populations[position..].rotate_right(1);
        }
        Ok(populations)
    }

    fn field_matches(
        &mut self,
        projected: &FieldDeclaration,
        original: &StateField,
    ) -> Result<(), Stop<E>> {
        if !self.order(projected.name(), &original.name)?.is_eq()
            || (projected.presence() == Presence::Optional) != original.optional
        {
            return Err(malformed("state-field-identity-or-presence"));
        }
        self.same_type(
            projected.value_type(),
            &original.value_type,
            "state-field-type",
        )
    }

    fn state(
        &mut self,
        types: &TypeEnvironment,
        view: &EffectiveView,
        grammar: &DeclarationKey,
        fields: &[FieldDeclaration],
        field_model: &crate::model::state::StateModel,
    ) -> Result<StateShape, Stop<E>> {
        let mut populations = Vec::new();
        let mut objects: Vec<(EffectiveId, NodeKey)> = Vec::new();
        for population in self.populations(view)? {
            self.work(1)?;
            let name = type_identity_segment(&population.key.package, &population.key.node)
                .ok_or_else(|| malformed("population-name"))?;
            let mut member: Option<&DeclarationKey> = None;
            for candidate in &population.member_types {
                self.declaration(view, candidate)?;
                if let Some(previous) = member {
                    if !self.key_order(candidate, previous)?.is_lt() {
                        continue;
                    }
                }
                member = Some(candidate);
            }
            let member = member.ok_or_else(|| malformed("population-member"))?;
            let object = self.declaration(view, member)?;
            let field = fields
                .get(populations.len())
                .ok_or_else(|| malformed("state-population"))?;
            if field.presence() != Presence::Required || !self.order(name, field.name())?.is_eq() {
                return Err(malformed("state-population"));
            }
            let (record, record_fields) = self.record(types, sequence(field.value_type())?)?;
            let native_fields =
                self.original_fields(field_model, member)?;
            if record_fields.len() != native_fields.len() {
                return Err(malformed("snapshot-field-cardinality"));
            }
            for (projected, native) in record_fields.iter().zip(native_fields.iter()) {
                self.field_matches(projected, native)?;
            }
            let mut seen = false;
            for (previous, key) in &objects {
                if previous
                    .compare_with_funding(object, &mut self.fund)?
                    .is_eq()
                {
                    if !key.compare_with_funding(record, &mut self.fund)?.is_eq() {
                        return Err(malformed("ambiguous-snapshot-record"));
                    }
                    seen = true;
                } else if key.compare_with_funding(record, &mut self.fund)?.is_eq() {
                    return Err(malformed("snapshot-record-for-two-object-types"));
                }
            }
            if !seen {
                let binding = (
                    object.try_clone_with_funding(&mut self.fund)?,
                    self.node(record)?,
                );
                self.push(&mut objects, binding)?;
            }
            let population = construct::plan_population(
                self.text(name)?,
                self.key(&population.key)?,
                object.try_clone_with_funding(&mut self.fund)?,
            );
            self.push(&mut populations, population)?;
        }
        let mut inline = Vec::new();
        let grammar_fields = self.original_fields(field_model, grammar)?;
        for native in grammar_fields.iter() {
            self.work(1)?;
            let mut shadowed = false;
            for population in &populations {
                if self.order(population.field(), &native.name)?.is_eq() {
                    shadowed = true;
                    break;
                }
            }
            if shadowed {
                continue;
            }
            let projected = fields
                .get(populations.len() + inline.len())
                .ok_or_else(|| malformed("state-inline-field"))?;
            self.field_matches(projected, native)?;
            let name = self.text(&native.name)?;
            self.push(&mut inline, name)?;
        }
        if populations.len() + inline.len() != fields.len() {
            return Err(malformed("state-field-cardinality"));
        }
        Ok((populations, inline, objects))
    }
}

type ReceiverShape = (
    Option<ValueType>,
    Option<NodeKey>,
    Vec<(EffectiveId, String)>,
);
type ArgumentFields = Vec<(String, ValueType)>;
type StateShape = (
    Vec<PlanPopulation>,
    Vec<String>,
    Vec<(EffectiveId, NodeKey)>,
);

fn valid_probability(ty: &ValueType) -> bool {
    let ValueType::Rational(domain) = ty else {
        return false;
    };
    domain.numerator().lower().is_zero()
        && domain.numerator().upper() == &Integer::one()
        && domain.denominator().lower() == &Integer::one()
        && domain.denominator().upper() == &super::plan_probability_denominator_limit()
}

/// Admit existing source-free CheckedPlan metadata over one actual native model.
/// The original operation and field loans must belong to the selected world.
///
/// # Errors
/// An original funding stop is the outer error. Shape, world and field-product
/// refusals remain in the inner error.
#[allow(clippy::too_many_arguments)]
pub fn admit_package_plan<E>(
    types: &TypeEnvironment,
    enum_members: &EnumMemberIndex,
    view: &EffectiveView,
    table: &OperationTable,
    probabilities: &CheckedProbabilisticModel,
    grammar: &EffectiveId,
    candidate: &ValueType,
    time: Option<&CheckedTimeSourceRef>,
    field_model: &crate::model::state::StateModel,
    fund: &mut dyn FnMut(ValueFundingRequest) -> Result<(), E>,
) -> Result<Result<CheckedPlan, PackagePlanAdmissionFailure>, ValueFundingError<E>> {
    let mut admission = Admission { fund };
    let admitted = (|| {
        let mut grammar_key = None;
        for (key, identity) in view.type_identities() {
            admission.work(1)?;
            if grammar
                .compare_with_funding(identity, &mut admission.fund)?
                .is_eq()
                && grammar_key.replace(key).is_some()
            {
                return Err(malformed("ambiguous-model-grammar"));
            }
        }
        let grammar_key = grammar_key
            .filter(|key| view.model_index().is_object_type(key))
            .ok_or_else(|| malformed("model-grammar"))?;
        if types
            .object_type_with_funding(grammar, &mut admission.fund)?
            .is_none()
        {
            return Err(malformed("grammar-world"));
        }
        let (plan, plan_fields) = admission.record(types, candidate)?;
        let length = admission.field(plan_fields, "length", Presence::Required)?;
        admission.same_type(length, &ValueType::Integer, "length")?;
        let initial = admission.field(plan_fields, "initial", Presence::Required)?;
        let final_state = admission.field(plan_fields, "final", Presence::Required)?;
        admission.same_type(initial, final_state, "initial-and-final-state")?;
        let (state, state_fields) = admission.record(types, initial)?;
        let steps = admission.field(plan_fields, "steps", Presence::Required)?;
        let (step, step_fields) = admission.record(types, sequence(steps)?)?;
        for name in ["before", "after"] {
            let step_state = admission.field(step_fields, name, Presence::Required)?;
            admission.same_type(initial, step_state, "step-state")?;
        }
        let index = admission.field(step_fields, "index", Presence::Required)?;
        admission.same_type(index, &ValueType::Integer, "step-index")?;
        let ordinal = admission.field(step_fields, "outcome_ordinal", Presence::Optional)?;
        admission.same_type(ordinal, &ValueType::Integer, "outcome-ordinal")?;
        let ValueType::Enum(operation_enum) =
            admission.field(step_fields, "operation", Presence::Required)?
        else {
            return Err(malformed("operation-enum"));
        };
        let argument_type = admission.field(step_fields, "arguments", Presence::Required)?;
        let (arguments, argument_fields) = admission.record(types, argument_type)?;
        let operations = admission.operations(view, table)?;
        admission.validate_enum(operation_enum, enum_members, &operations)?;
        let (receiver_type, receiver_union, receiver_cases) =
            admission.receivers(types, step_fields, &operations)?;
        let (argument_fields, probabilistic) =
            admission.arguments(argument_fields, probabilities, &operations)?;
        if let Some(time) = time {
            for (record, field) in [(plan_fields, "elapsed"), (step_fields, "delay")] {
                let ValueType::Quantity(unit) =
                    admission.field(record, field, Presence::Required)?
                else {
                    return Err(malformed("time-source-unit"));
                };
                let unit = unit
                    .declared_key()
                    .ok_or_else(|| malformed("time-source-unit"))?;
                if !unit
                    .compare_with_funding(time.unit_node(), &mut admission.fund)?
                    .is_eq()
                {
                    return Err(malformed("time-source-unit"));
                }
            }
        }
        if probabilistic {
            let probability = admission.field(plan_fields, "probability", Presence::Required)?;
            admission.work(1)?;
            if !valid_probability(probability) {
                return Err(malformed("probability-type"));
            }
        }
        admission.layout(
            plan_fields,
            ["length", "final", "initial", "steps"]
                .into_iter()
                .chain(time.map(|_| "elapsed"))
                .chain(probabilistic.then_some("probability")),
        )?;
        admission.layout(
            step_fields,
            ["index", "operation"]
                .into_iter()
                .chain(receiver_type.is_some().then_some("receiver"))
                .chain(["outcome_ordinal", "arguments", "before", "after"])
                .chain(time.map(|_| "delay")),
        )?;
        let (populations, inline, object_bindings) =
            admission.state(types, view, grammar_key, state_fields, field_model)?;
        let mut plan_operations: Vec<PlanOperation> = Vec::new();
        for (_, owner, declaration) in operations {
            admission.work(1)?;
            let mut parameters = Vec::new();
            for (name, ty) in declaration.parameters() {
                let parameter = (
                    admission.text(name)?,
                    ty.try_clone_with_funding(&mut admission.fund)?,
                );
                admission.push(&mut parameters, parameter)?;
            }
            let operation = construct::plan_operation(
                owner.try_clone_with_funding(&mut admission.fund)?,
                admission.text(declaration.name())?,
                parameters,
            );
            admission.push(&mut plan_operations, operation)?;
        }
        let plan = admission.node(plan)?;
        let state = admission.node(state)?;
        let step = admission.node(step)?;
        let arguments = admission.node(arguments)?;
        let grammar = grammar.try_clone_with_funding(&mut admission.fund)?;

        let objects = admission.snapshot_bindings(object_bindings)?;
        Ok(construct::checked_plan(construct::plan_shape(
            plan,
            state,
            step,
            arguments,
            receiver_type,
            receiver_union,
            receiver_cases,
            grammar,
            inline,
            objects,
            populations,
            plan_operations,
            argument_fields,
        )))
    })();
    match admitted {
        Ok(plan) => Ok(Ok(plan)),
        Err(Stop::Admission(original)) => Ok(Err(original)),
        Err(Stop::Funding(original)) => Err(original),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause, OriginalDeclarationKey, PathSegment};
    use ix_trace_rs::trace;

    fn bindings() -> Vec<(EffectiveId, NodeKey)> {
        ["First", "Second"]
            .into_iter()
            .map(|name| {
                (
                    EffectiveId::new(None, OriginalDeclarationKey::new("fixture/plan", name)),
                    NodeKey::new("fixture/plan", vec![PathSegment::Text(name.to_owned())], 0)
                        .unwrap(),
                )
            })
            .collect()
    }

    /// The admitted entry charge precedes transfer into the original shape map.
    #[trace("FR-1012-AC-18", "FR-940-AC-67")]
    #[test]
    fn package_plan_snapshot_map_keeps_the_exact_original_storage_boundary() {
        let expected = bindings();
        let needed = expected.len() * size_of::<(EffectiveId, NodeKey)>().max(256);
        for allowance in [needed - 1, needed] {
            let mut remaining = allowance;
            let mut copied = Admission {
                fund: &mut |event| {
                    if let ValueFundingRequest::InitializePayload {
                        retention: filament_exact::ValueRetention::Kept,
                        initialized_bytes,
                    } = event
                    {
                        remaining = remaining
                            .checked_sub(initialized_bytes)
                            .ok_or((allowance, initialized_bytes))?;
                    }
                    Ok(())
                },
            };
            let result = copied.snapshot_bindings(bindings());
            if allowance == needed {
                assert_eq!(
                    result.unwrap(),
                    expected.iter().cloned().collect::<BTreeMap<_, _>>()
                );
                assert_eq!(remaining, 0);
            } else {
                assert_eq!(remaining, allowance - needed / 2);
                assert!(matches!(
                    result,
                    Err(ValueFundingError::Policy((bound, requested))) if bound == allowance && requested == needed / 2
                ));
            }
        }
    }

    /// The original cancellation after the first prepaid insertion refuses a full shape.
    #[trace("FR-1012-AC-18", "FR-940-AC-67")]
    #[test]
    fn package_plan_snapshot_map_polls_between_original_insertions() {
        let cancel = Cancel::new();
        let mut charges = 0;
        let mut polls = 0;
        let result = Admission {
            fund: &mut |event| {
                if matches!(event, ValueFundingRequest::Work { units: 1 }) && polls == 1 {
                    cancel.cancel(CancelCause::Requested);
                }
                if let Some(original) = cancel.cause() {
                    return Err(original);
                }
                match event {
                    ValueFundingRequest::InitializePayload { .. } => charges += 1,
                    ValueFundingRequest::Work { units: 0 } => polls += 1,
                    _ => {}
                }
                Ok(())
            },
        }
        .snapshot_bindings(bindings());
        assert!(matches!(
            result,
            Err(ValueFundingError::Policy(CancelCause::Requested))
        ));
        assert_eq!(charges, 1);
        assert_eq!(polls, 1);
    }
}
