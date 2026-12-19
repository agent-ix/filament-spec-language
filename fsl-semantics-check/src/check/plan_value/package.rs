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
    Bounds, CollectionKind, EffectiveId, EnumShape, Integer, Needed, NodeKey, PhysicalStop,
    Presence, Stop, StorageBudget, StorageLease, ValueType,
};
use filament_semantic_value::declaration::{
    CompositeShape, EnvironmentFailure, FieldDeclaration, TypeEnvironment,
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

/// Why one admission step did not complete: the kernel stopped it, or the
/// plan metadata refused.
enum Refused {
    Stopped(Stop),
    Admission(PackagePlanAdmissionFailure),
}

impl From<Stop> for Refused {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn malformed(fact: &'static str) -> Refused {
    Refused::Admission(PackagePlanAdmissionFailure::Malformed(fact))
}

fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn allocation(requested_bytes: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation { requested_bytes })
}

/// The admission's bounded work: the cancellation handle is polled before
/// each unit of work, and every owned copy the admission builds is reserved
/// from the caller's storage owner before it is allocated. The reservation
/// is held until the admission ends.
struct Admission<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    lease: StorageLease,
}

impl<'a> Admission<'a> {
    fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            bounds,
            storage,
            lease: storage.reserve(0)?,
        })
    }

    fn poll(&self) -> Result<(), Stop> {
        self.bounds.poll()
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), Stop> {
        let bytes = u64::try_from(bytes).map_err(|_| capacity())?;
        let live = self.lease.bytes().checked_add(bytes).ok_or_else(capacity)?;
        self.lease.resize(live)
    }

    fn order(&self, left: &str, right: &str) -> Result<Ordering, Stop> {
        self.poll()?;
        Ok(left.cmp(right))
    }

    fn text(&mut self, source: &str) -> Result<String, Stop> {
        self.poll()?;
        let bytes = source.len();
        let mut result = String::new();
        if bytes != 0 {
            self.reserve(bytes)?;
            result
                .try_reserve_exact(bytes)
                .map_err(|_| allocation(bytes))?;
            result.push_str(source);
        }
        Ok(result)
    }

    fn key(&mut self, source: &DeclarationKey) -> Result<DeclarationKey, Stop> {
        Ok(DeclarationKey {
            package: self.text(&source.package)?,
            node: self.text(&source.node)?,
        })
    }

    fn key_order(&self, left: &DeclarationKey, right: &DeclarationKey) -> Result<Ordering, Stop> {
        self.poll()?;
        Ok(left.cmp(right))
    }

    fn node(&self, source: &NodeKey) -> Result<NodeKey, Stop> {
        self.poll()?;
        Ok(source.clone())
    }

    fn same_node(&self, left: &NodeKey, right: &NodeKey) -> Result<bool, Stop> {
        self.poll()?;
        Ok(left == right)
    }

    fn identity(&self, source: &EffectiveId) -> Result<EffectiveId, Stop> {
        self.poll()?;
        Ok(source.clone())
    }

    fn same_identity(&self, left: &EffectiveId, right: &EffectiveId) -> Result<bool, Stop> {
        self.poll()?;
        Ok(left == right)
    }

    fn value_type(&self, source: &ValueType) -> Result<ValueType, Stop> {
        source.checked_copy(self.bounds, self.storage)
    }

    fn push<T>(&mut self, items: &mut Vec<T>, item: T) -> Result<(), Stop> {
        self.poll()?;
        if items.len() == items.capacity() {
            let next = items.len().checked_add(1).ok_or_else(capacity)?;
            let requested = Layout::array::<T>(next).map_err(|_| capacity())?.size();
            self.reserve(size_of::<T>())?;
            items
                .try_reserve_exact(1)
                .map_err(|_| allocation(requested))?;
        }
        items.push(item);
        Ok(())
    }

    fn original_fields(
        &self,
        model: &crate::model::state::StateModel,
        key: &DeclarationKey,
    ) -> Result<std::sync::Arc<Vec<StateField>>, Refused> {
        use crate::model::observation::ObservationPreparationError as Preparation;
        match model.prepared_fields_with_budget(key, self.bounds) {
            Ok(fields) => fields.ok_or_else(|| malformed("original-plan-field-product")),
            Err(Preparation::Stopped(stop)) => Err(Refused::Stopped(stop)),
            Err(Preparation::Native(original)) => Err(Refused::Admission(
                PackagePlanAdmissionFailure::FieldProduct(original),
            )),
            // Reading a prepared field product prepares no clock identity,
            // origin or object closure.
            Err(
                Preparation::ClockIdentity(_)
                | Preparation::Origins(_)
                | Preparation::ObjectClosure(_),
            ) => Err(malformed("original-plan-field-product")),
        }
    }

    fn snapshot_bindings(
        &mut self,
        original: Vec<(EffectiveId, NodeKey)>,
    ) -> Result<BTreeMap<EffectiveId, NodeKey>, Stop> {
        // The entry and its share of the tree's nodes are reserved before
        // each insertion. An allocator failure inside std BTreeMap aborts.
        let bytes_per_entry = size_of::<(EffectiveId, NodeKey)>().max(256);
        let mut bindings = BTreeMap::new();
        for (identity, record) in original {
            self.poll()?;
            self.reserve(bytes_per_entry)?;
            bindings.insert(identity, record);
        }
        Ok(bindings)
    }

    fn declaration<'m>(
        &self,
        view: &'m EffectiveView,
        key: &DeclarationKey,
    ) -> Result<&'m EffectiveId, Refused> {
        for (declared, identity) in view.type_identities() {
            if self.key_order(declared, key)?.is_eq() {
                return Ok(identity);
            }
        }
        Err(malformed("model-type-declaration"))
    }

    fn field<'m>(
        &self,
        fields: &'m [FieldDeclaration],
        name: &'static str,
        presence: Presence,
    ) -> Result<&'m ValueType, Refused> {
        for field in fields {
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
        &self,
        types: &'m TypeEnvironment,
        ty: &'m ValueType,
    ) -> Result<(&'m NodeKey, &'m [FieldDeclaration]), Refused> {
        let ValueType::Composite(key) = ty else {
            return Err(malformed("record-type"));
        };
        let declaration = types
            .composite(key, self.bounds, self.storage)?
            .ok_or_else(|| malformed("record-declaration"))?;
        let CompositeShape::Record(fields) = declaration.shape() else {
            return Err(malformed("record-shape"));
        };
        Ok((key, fields))
    }

    fn layout(
        &self,
        fields: &[FieldDeclaration],
        mut expected: impl Iterator<Item = &'static str>,
    ) -> Result<(), Refused> {
        for field in fields {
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

    /// Exact declared-type identity: the kernel's structural `ValueType`
    /// equality, after a poll.
    fn same_type(
        &self,
        left: &ValueType,
        right: &ValueType,
        fact: &'static str,
    ) -> Result<(), Refused> {
        self.poll()?;
        if left == right {
            Ok(())
        } else {
            Err(malformed(fact))
        }
    }
}

fn sequence(ty: &ValueType) -> Result<&ValueType, Refused> {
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

impl Admission<'_> {
    fn operations<'m>(
        &mut self,
        view: &'m EffectiveView,
        table: &'m OperationTable,
    ) -> Result<Vec<Operation<'m>>, Refused> {
        let mut operations: Vec<Operation<'m>> = Vec::new();
        for record in &view.domain_package().records {
            self.poll()?;
            let DomainPackageRecord::OperationMember(record) = record else {
                continue;
            };
            if !view.model_index().is_object_type(&record.owner) {
                continue;
            }
            let owner = self.declaration(view, &record.owner)?;
            let name = member_identity_name(&record.owner.node, &record.key.node)
                .ok_or_else(|| malformed("operation-identity"))?;
            let owner_key = self.identity(owner)?;
            let mut found = None;
            for declaration in table.declared_by(owner_key) {
                self.poll()?;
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
    ) -> Result<(), Refused> {
        if !declaration.effect().creates.is_empty()
            || original.result.is_some()
                != (declaration.result().is_some() || declaration.clock_result())
        {
            return Err(malformed("operation-signature"));
        }
        let mut data = declaration.parameters().iter().enumerate();
        let mut clocks = declaration.clock_parameters().iter().peekable();
        for (position, parameter) in original.parameters.iter().enumerate() {
            self.poll()?;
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
    ) -> Result<(), Refused> {
        if shape.is_ordered() {
            return Err(malformed("operation-enum-order"));
        }
        let mut declaration: Option<&NodeKey> = None;
        let mut previous = None;
        let mut count = 0;
        let mut total = 0;
        for (rank, variant) in shape.variants().enumerate() {
            self.poll()?;
            let member = members
                .resolve(variant, self.bounds, self.storage)?
                .ok_or_else(|| malformed("operation-enum-member"))?;
            if member.is_ordered()
                || member.position() != rank
                || !self.order(member.case(), variant.case())?.is_eq()
                || member.declaration_members().get(rank).is_none()
            {
                return Err(malformed("operation-enum-member"));
            }
            if let Some(key) = declaration {
                if !self.same_node(key, member.declaration_ref())? {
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
    ) -> Result<ReceiverShape, Refused> {
        if operations.is_empty() {
            return Ok((None, None, Vec::new()));
        }
        let receiver = self.field(step, "receiver", Presence::Required)?;
        let ValueType::Composite(key) = receiver else {
            return Err(malformed("receiver-union"));
        };
        let declaration = types
            .composite(key, self.bounds, self.storage)?
            .ok_or_else(|| malformed("receiver-union"))?;
        let CompositeShape::Union(members) = declaration.shape() else {
            return Err(malformed("receiver-union"));
        };
        let settled = types
            .union_key(self.node(key)?)
            .ok_or_else(|| malformed("receiver-case-identity"))?;
        let mut cases: Vec<(EffectiveId, String)> = Vec::new();
        for (_, owner, _) in operations {
            self.poll()?;
            let mut seen = false;
            for (previous, _) in &cases {
                if self.same_identity(previous, owner)? {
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
            if !self.same_identity(payload, owner)?
                || !self.same_node(verified.declaration(), &settled)?
            {
                return Err(malformed("receiver-payload"));
            }
            let case = (self.identity(owner)?, self.text(member.identifier())?);
            self.push(&mut cases, case)?;
        }
        if cases.len() != members.len() {
            return Err(malformed("receiver-union-cardinality"));
        }
        Ok((
            Some(self.value_type(receiver)?),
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
    ) -> Result<bool, Refused> {
        let mut found = false;
        for random in model.random_parameters() {
            self.poll()?;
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
    ) -> Result<(ArgumentFields, bool), Refused> {
        let mut fields: ArgumentFields = Vec::new();
        let mut probabilistic = false;
        for (_, _, operation) in operations {
            self.poll()?;
            for (name, ty) in operation.parameters() {
                self.poll()?;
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
                    self.poll()?;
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
                let field = (self.text(name)?, self.value_type(ty)?);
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
    ) -> Result<Vec<&'m PopulationRecord>, Refused> {
        let mut populations: Vec<&PopulationRecord> = Vec::new();
        for record in &view.domain_package().records {
            self.poll()?;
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
            self.poll()?;
            populations[position..].rotate_right(1);
        }
        Ok(populations)
    }

    fn field_matches(
        &mut self,
        projected: &FieldDeclaration,
        original: &StateField,
    ) -> Result<(), Refused> {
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
    ) -> Result<StateShape, Refused> {
        let mut populations = Vec::new();
        let mut objects: Vec<(EffectiveId, NodeKey)> = Vec::new();
        for population in self.populations(view)? {
            self.poll()?;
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
            let native_fields = self.original_fields(field_model, member)?;
            if record_fields.len() != native_fields.len() {
                return Err(malformed("snapshot-field-cardinality"));
            }
            for (projected, native) in record_fields.iter().zip(native_fields.iter()) {
                self.field_matches(projected, native)?;
            }
            let mut seen = false;
            for (previous, key) in &objects {
                if self.same_identity(previous, object)? {
                    if !self.same_node(key, record)? {
                        return Err(malformed("ambiguous-snapshot-record"));
                    }
                    seen = true;
                } else if self.same_node(key, record)? {
                    return Err(malformed("snapshot-record-for-two-object-types"));
                }
            }
            if !seen {
                let binding = (self.identity(object)?, self.node(record)?);
                self.push(&mut objects, binding)?;
            }
            let population = construct::plan_population(
                self.text(name)?,
                self.key(&population.key)?,
                self.identity(object)?,
            );
            self.push(&mut populations, population)?;
        }
        let mut inline = Vec::new();
        let grammar_fields = self.original_fields(field_model, grammar)?;
        for native in grammar_fields.iter() {
            self.poll()?;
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
/// Every comparison polls `bounds`, and every owned copy is reserved from
/// `storage` for the duration of the admission.
///
/// The inner error is a shape, world or field-product refusal.
///
/// # Errors
///
/// The kernel stop of a cancellation, a value limit or a storage refusal.
#[allow(clippy::too_many_arguments)]
pub fn admit_package_plan(
    types: &TypeEnvironment,
    enum_members: &EnumMemberIndex,
    view: &EffectiveView,
    table: &OperationTable,
    probabilities: &CheckedProbabilisticModel,
    grammar: &EffectiveId,
    candidate: &ValueType,
    time: Option<&CheckedTimeSourceRef>,
    field_model: &crate::model::state::StateModel,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<CheckedPlan, PackagePlanAdmissionFailure>, Stop> {
    let mut admission = Admission::new(bounds, storage)?;
    let admitted = (|| {
        let mut grammar_key = None;
        for (key, identity) in view.type_identities() {
            if admission.same_identity(grammar, identity)? && grammar_key.replace(key).is_some() {
                return Err(malformed("ambiguous-model-grammar"));
            }
        }
        let grammar_key = grammar_key
            .filter(|key| view.model_index().is_object_type(key))
            .ok_or_else(|| malformed("model-grammar"))?;
        admission.poll()?;
        if types.object_type_ref(grammar).is_none() {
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
                if !admission.same_node(unit, time.unit_node())? {
                    return Err(malformed("time-source-unit"));
                }
            }
        }
        if probabilistic {
            let probability = admission.field(plan_fields, "probability", Presence::Required)?;
            admission.poll()?;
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
            admission.poll()?;
            let mut parameters = Vec::new();
            for (name, ty) in declaration.parameters() {
                let parameter = (admission.text(name)?, admission.value_type(ty)?);
                admission.push(&mut parameters, parameter)?;
            }
            let operation = construct::plan_operation(
                admission.identity(owner)?,
                admission.text(declaration.name())?,
                parameters,
            );
            admission.push(&mut plan_operations, operation)?;
        }
        let plan = admission.node(plan)?;
        let state = admission.node(state)?;
        let step = admission.node(step)?;
        let arguments = admission.node(arguments)?;
        let grammar = admission.identity(grammar)?;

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
        Err(Refused::Admission(original)) => Ok(Err(original)),
        Err(Refused::Stopped(stop)) => Err(stop),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause, OriginalDeclarationKey, PathSegment, StorageClass};
    use ix_trace_rs::trace;

    use crate::check::stage_exec::StageExec;

    fn bindings(exec: &StageExec) -> Vec<(EffectiveId, NodeKey)> {
        ["First", "Second"]
            .into_iter()
            .map(|name| {
                let original = OriginalDeclarationKey::construct(
                    "fixture/plan".to_owned(),
                    name.to_owned(),
                    exec.bounds(),
                    exec.storage(),
                )
                .unwrap();
                (
                    EffectiveId::construct(None, original, exec.bounds(), exec.storage()).unwrap(),
                    NodeKey::construct(
                        "fixture/plan".to_owned(),
                        vec![PathSegment::Text(name.to_owned())],
                        0,
                        exec.bounds(),
                        exec.storage(),
                    )
                    .unwrap(),
                )
            })
            .collect()
    }

    /// Each entry of the original shape map is reserved before it is
    /// inserted, so a storage owner one byte short of both entries refuses.
    #[trace("FR-1012-AC-18", "FR-940-AC-67")]
    #[test]
    fn package_plan_snapshot_map_keeps_the_exact_original_storage_boundary() {
        let exec = StageExec::roomy();
        let expected = bindings(&exec);
        let entry = size_of::<(EffectiveId, NodeKey)>().max(256);
        let needed = u64::try_from(expected.len() * entry).unwrap();
        for bound in [needed - 1, needed] {
            let storage = StorageBudget::new(StorageClass::Builder, bound);
            let result = Admission::new(exec.bounds(), &storage)
                .unwrap()
                .snapshot_bindings(bindings(&exec));
            if bound == needed {
                assert_eq!(
                    result.unwrap(),
                    expected.iter().cloned().collect::<BTreeMap<_, _>>()
                );
            } else {
                assert_eq!(
                    result,
                    Err(Stop::Physical(PhysicalStop::WorkspaceLimit {
                        class: StorageClass::Builder,
                        bound,
                        requested: Needed::Exact(needed),
                    }))
                );
            }
            assert_eq!(storage.live(), 0, "the admission's reservation is released");
        }
    }

    /// A requested cancellation stops the shape map with the kernel's own
    /// cancellation stop, never a partial map.
    #[trace("FR-1012-AC-18", "FR-940-AC-67")]
    #[test]
    fn package_plan_snapshot_map_polls_between_original_insertions() {
        let roomy = StageExec::roomy();
        let cancel = Cancel::new();
        let exec = StageExec::observing(cancel.clone());
        let original = bindings(&roomy);
        cancel.cancel(CancelCause::Requested);
        let result = Admission::new(exec.bounds(), exec.storage())
            .unwrap()
            .snapshot_bindings(original);
        assert_eq!(
            result,
            Err(Stop::Cancelled {
                cause: CancelCause::Requested
            })
        );
    }
}
