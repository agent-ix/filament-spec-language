// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit the children of each Exact type in the existing program arena.

use std::borrow::Cow;

use filament_contract_model::{
    CheckedNodeId, CheckedNodeOwner, CheckedOccurrenceRole, CheckedPackageV2, CheckedTerm,
    ExactTypeProjectionBoundedError, SelectedExactIdentities, SelectedExactIdentity,
    SelectedModelUnionRow, SelectedRecordView, SelectedSourceUnionRow,
};
use filament_exact::{
    Bounds, CardinalityBound, EffectiveId, Needed, NodeKey, PhysicalStop, PopulationId, Stop,
    StorageBudget, StorageLease, UnionMember, ValueType,
};
use fsl_package_base::unit_world::AdmittedUnitWorld;
use ix_trace_rs::implements;
use super::{
    Field, FieldInput, Order, PopulationObject, PopulationObservation, PopulationRelationship,
    Presence, ProductDeclaration, ReferenceDomain, RelationshipDeclaration, RelationshipLink,
    ScalarLaw, Shape, ShapeInput, Size, SumDeclaration, UnicodeProfile,
};
use crate::term::storage::push;
use crate::term::{
    Diagnostic, DiagnosticCode, Occurrence, ProgramBuilder, ProofRefusal, ReadBinding, ReadDomain,
    ReadSite, ShapeId,
};

mod model_union;

/// Original lexical parameters reached in a checked collection body.
#[derive(Clone, Copy, Debug)]
pub enum QueryBinders<'a> {
    /// An ordinary query's optional element parameter.
    Element(Option<&'a CheckedNodeId>),
    /// An accumulation's parameters, in formal order.
    Accumulation {
        /// The prior total, when reached by the body.
        accumulator: Option<&'a CheckedNodeId>,
        /// The current source element, when reached by the body.
        element: Option<&'a CheckedNodeId>,
    },
}

/// One original declared field, including its Exact positional type.
#[derive(Clone, Copy, Debug)]
pub struct DeclaredField<'a> {
    /// Checked declaration identity and position.
    pub identity: FieldInput<'a>,
    /// Original type at this position.
    pub ty: &'a ValueType,
    /// Original presence and nullability.
    pub presence: Presence,
}

/// One original sum alternative, in declaration order.
#[derive(Clone, Debug)]
pub struct DeclaredArm<'a> {
    /// The original ordered payload.
    pub fields: Cow<'a, [DeclaredField<'a>]>,
}

/// The declaration owner's view of one resolved nominal type.
#[derive(Clone, Copy, Debug)]
pub enum Nominal<'a> {
    /// A checked record or tuple in declaration order.
    Product(ProductDeclaration<'a>, &'a [DeclaredField<'a>]),
    /// A checked union and its alternatives in declaration order.
    Sum(SumDeclaration<'a>, &'a [DeclaredArm<'a>]),
}

/// One position inside the checked read's domain.
#[derive(Clone, Copy, Debug)]
pub enum DomainStep<'a> {
    /// A declared field or tuple position.
    Field(FieldInput<'a>),
    /// A checked union or concrete record alternative.
    Alternative(u32),
    /// The present value of an option.
    Present,
    /// A collection element.
    Element,
    /// A map key.
    Key,
    /// A map value.
    Value,
    /// A population member.
    PopulationObject,
    /// The fields of one admitted concrete object in the population.
    ConcreteObject(&'a EffectiveId),
}

#[derive(Clone, Copy)]
struct DomainPosition<'a> {
    step: DomainStep<'a>,
    parent: Option<usize>,
}

/// An original checked read and its particular nested domain.
#[derive(Clone, Copy)]
pub struct DomainSite<'path, 'a> {
    read: ReadSite<'a>,
    domain: ReadDomain<'a>,
    positions: &'path [DomainPosition<'a>],
    position: Option<usize>,
}

impl<'path, 'a> DomainSite<'path, 'a> {
    /// The exact checked occurrence, phase, lane and access path.
    pub const fn read(self) -> ReadSite<'a> {
        self.read
    }

    /// The original Exact domain at this precise nested position.
    pub const fn domain(self) -> ReadDomain<'a> {
        self.domain
    }

    /// The nested path from this position back to the checked read.
    pub fn steps(self) -> impl Iterator<Item = DomainStep<'a>> + use<'path, 'a> {
        std::iter::successors(self.position, move |index| self.positions[*index].parent)
            .map(move |index| self.positions[index].step)
    }
}

/// Borrow the original declaration and observation loans for a shape draft.
/// This view supplies source facts to a draft. Sealing the member still
/// requires the checked producer to admit those facts for its original job.
pub trait Declarations<'a> {
    /// The existing FSL identity rows used to project checked term domains.
    fn exact_identities(&self) -> &SelectedExactIdentities;
    /// Borrow the selected package's original authenticated unit scope.
    fn quantity_scope(&self, _package: &'a CheckedPackageV2) -> Option<&'a AdmittedUnitWorld<'a>> {
        None
    }
    /// A retained Exact type for the checked intermediate node in this package.
    ///
    /// The producer validates the loan through the original checked type
    /// projection before using it to shape a site.
    fn inferred_type(
        &self,
        _package: &'a CheckedPackageV2,
        _subject: &CheckedNodeId,
    ) -> Option<&'a ValueType> {
        None
    }
    /// Read the original lexical binder of this single-binder checked query.
    /// An unused binder has no reached parameter node.
    fn query_binder(
        &self,
        _original: Occurrence<'a>,
        _query: &'a CheckedTerm,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<'a, Option<&'a CheckedNodeId>> {
        Ok(None)
    }
    /// Read the original introduced binders in the checked query's order.
    fn query_binders(
        &self,
        original: Occurrence<'a>,
        query: &'a CheckedTerm,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<'a, QueryBinders<'a>> {
        self.query_binder(original, query, bounds, storage)
            .map(QueryBinders::Element)
    }
    /// The original declaration of a named type, if it is available.
    fn nominal(&'a self, key: &NodeKey) -> Option<Nominal<'a>>;
    /// Visit proper record descendants from the original declaration
    /// owner's conformance table, in that table's original order.
    /// Return true after visiting the complete table, including an empty
    /// table. Return false if this projection has no original model owner.
    fn record_descendants(
        &self,
        _: &NodeKey,
        _: &Bounds,
        _: &StorageBudget,
        _: &mut dyn FnMut(NodeKey) -> Result<'a, ()>,
    ) -> Result<'a, bool> {
        Ok(false)
    }
    /// The original population of this positional reference type.
    fn reference(&self, site: DomainSite<'_, 'a>) -> Result<'a, Option<ReferenceDomain<'a>>>;
    /// The object type and identity owned by this positional population.
    fn population(
        &self,
        site: DomainSite<'_, 'a>,
    ) -> Result<'a, Option<(&'a ValueType, &'a PopulationId)>>;

    /// Borrow the original member reference domain for a named population
    /// read from the checked clause's bounds.
    fn named_population(&self, _: DomainSite<'_, 'a>) -> Result<'a, Option<ReferenceDomain<'a>>> {
        Ok(None)
    }

    /// The original observed live keys for this exact population identity.
    fn population_observation(&self, _: &PopulationId) -> Option<PopulationObservation<'a>> {
        None
    }

    /// Visit the effective fields of every allowed concrete population type.
    ///
    /// The declaration owner keeps the original slots and types borrowed for
    /// the checked shape arena. The live census does not select the types.
    fn population_objects(
        &self,
        _: Occurrence<'a>,
        _: &PopulationId,
        _: &EffectiveId,
        _: &mut dyn FnMut(
            &'a EffectiveId,
            &mut dyn Iterator<Item = Result<'a, DeclaredField<'a>>>,
        ) -> Result<'a, ()>,
    ) -> Result<'a, ()> {
        Ok(())
    }

    /// Visit original relationship declarations and their listed link observations.
    ///
    /// Each listed extent lends its links in retained order. None completeness
    /// denotes an unlisted extent with no link rows.
    fn population_relationships(
        &self,
        _: Occurrence<'a>,
        _: &PopulationId,
        _: &EffectiveId,
        _: &mut dyn FnMut(
            RelationshipDeclaration<'a>,
            Option<bool>,
            &mut dyn Iterator<Item = RelationshipLink<'a>>,
        ) -> Result<'a, ()>,
    ) -> Result<'a, ()> {
        Ok(())
    }
}

type Result<'a, T> = std::result::Result<T, ProofRefusal<'a>>;

impl<'a, Job, Snapshot, Abi> ProgramBuilder<'a, Job, Snapshot, Abi> {
    /// Intern the checked positional type in this draft, keeping all children
    /// in the same arena. Nominal recursion reuses its reserved declaration.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn project_shape(
        &mut self,
        read: ReadSite<'a>,
        declarations: &'a impl Declarations<'a>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<'a, ShapeId> {
        self.project_shape_with_reference(read, declarations, bounds, storage, None)
    }

    pub(crate) fn project_shape_with_reference(
        &mut self,
        read: ReadSite<'a>,
        declarations: &'a impl Declarations<'a>,
        bounds: &Bounds,
        storage: &StorageBudget,
        reference_source: Option<ReferenceDomain<'a>>,
    ) -> Result<'a, ShapeId> {
        let mut work = Projection {
            builder: self,
            declarations,
            bounds,
            storage,
            read,
            pending: Vec::new(),
            nominal: Vec::new(),
            positions: Vec::new(),
            position: None,
            reference_source,
            scratch: storage.reserve(0)?,
            retained: storage.reserve(0)?,
        };
        let root = work.enqueue(read.read_domain(), None)?;
        while let Some((id, ty, position)) = work.pending.pop() {
            work.bounds.poll()?;
            work.position = position;
            let shape = work.shape(id, ty)?;
            work.builder.define_projected_shape(id, ty, shape)?;
        }
        if let Some(owner) = &mut work.builder.shape_storage {
            owner
                .merge(work.retained)
                .map_err(|_| Diagnostic::new(DiagnosticCode::ForeignOwner))?;
        } else {
            work.builder.shape_storage = Some(work.retained);
        }
        Ok(root)
    }
}

struct Projection<'work, 'a, J, S, A, D> {
    builder: &'work mut ProgramBuilder<'a, J, S, A>,
    declarations: &'a D,
    bounds: &'work Bounds,
    storage: &'work StorageBudget,
    read: ReadSite<'a>,
    pending: Vec<(ShapeId, ReadDomain<'a>, Option<usize>)>,
    nominal: Vec<(&'a NodeKey, ShapeId, Option<usize>, bool)>,
    positions: Vec<DomainPosition<'a>>,
    position: Option<usize>,
    reference_source: Option<ReferenceDomain<'a>>,
    scratch: StorageLease,
    retained: StorageLease,
}

fn shape_input(domain: ReadDomain<'_>) -> ShapeInput<'_> {
    match domain {
        ReadDomain::Exact(domain) => ShapeInput::from_exact(domain),
        ReadDomain::Population(capacity) => ShapeInput::Population(Some(capacity)),
    }
}

enum NominalOrigin<'id> {
    ClosedProduct,
    ModelRecord,
    Union(&'id SelectedSourceUnionRow),
    ModelUnion(&'id SelectedModelUnionRow),
}

impl<'a, J, S, A, D: Declarations<'a>> Projection<'_, 'a, J, S, A, D> {
    fn enqueue(&mut self, ty: ReadDomain<'a>, position: Option<usize>) -> Result<'a, ShapeId> {
        let exact = self.exact_map_slot(position);
        let nominal = match shape_input(ty) {
            ShapeInput::Composite(key) => Some(key),
            _ => None,
        };
        if let Some(key) = nominal {
            for (seen, id, enclosing, same_slot) in &self.nominal {
                self.bounds.poll()?;
                if *seen == key && *same_slot == exact && self.encloses(*enclosing, position)? {
                    return Ok(*id);
                }
            }
        }
        let id = self.reserve_shape()?;
        push(
            &mut self.pending,
            (id, ty, position),
            &mut self.scratch,
            self.storage,
        )?;
        if let Some(key) = nominal {
            push(
                &mut self.nominal,
                (key, id, position, exact),
                &mut self.scratch,
                self.storage,
            )?;
        }
        Ok(id)
    }

    fn exact_map_slot(&self, position: Option<usize>) -> bool {
        // Exact's map admission checks the direct key and value against their
        // exact descriptors. FR-359's conformance rule for the fields inside
        // an admitted record still applies to those nested slots.
        position.is_some_and(|position| {
            matches!(
                self.positions[position].step,
                DomainStep::Key | DomainStep::Value
            )
        })
    }

    fn encloses(&self, ancestor: Option<usize>, mut position: Option<usize>) -> Result<'a, bool> {
        while let Some(current) = position {
            self.bounds.poll()?;
            if ancestor == position {
                return Ok(true);
            }
            position = self.positions[current].parent;
        }
        Ok(ancestor.is_none())
    }

    fn position(&mut self, step: DomainStep<'a>, parent: Option<usize>) -> Result<'a, usize> {
        let id = self.positions.len();
        push(
            &mut self.positions,
            DomainPosition { step, parent },
            &mut self.scratch,
            self.storage,
        )?;
        Ok(id)
    }

    fn child(&mut self, ty: &'a ValueType, step: DomainStep<'a>) -> Result<'a, ShapeId> {
        let position = self.position(step, self.position)?;
        self.enqueue(ReadDomain::Exact(ty), Some(position))
    }

    fn site(&self, domain: ReadDomain<'a>) -> DomainSite<'_, 'a> {
        DomainSite {
            read: self.read,
            domain,
            positions: &self.positions,
            position: self.position,
        }
    }

    fn fields(
        &mut self,
        fields: &[DeclaredField<'a>],
        parent: Option<usize>,
    ) -> Result<'a, Box<[Field]>> {
        retain::<Field>(&mut self.retained, fields.len())?;
        retain::<FieldInput<'_>>(&mut self.retained, fields.len())?;
        let mut projected = Vec::new();
        for field in fields {
            let projected_field = self.field(*field, parent)?;
            push(
                &mut projected,
                projected_field,
                &mut self.scratch,
                self.storage,
            )?;
        }
        Ok(projected.into_boxed_slice())
    }

    fn field(&mut self, field: DeclaredField<'a>, parent: Option<usize>) -> Result<'a, Field> {
        self.bounds.poll()?;
        let position = self.position(DomainStep::Field(field.identity), parent)?;
        let shape = self.enqueue(ReadDomain::Exact(field.ty), Some(position))?;
        Ok(self.builder.field(field.identity, shape, field.presence)?)
    }

    fn shape(&mut self, id: ShapeId, ty: ReadDomain<'a>) -> Result<'a, Shape<'a>> {
        let missing = || Diagnostic::new(DiagnosticCode::MissingMember);
        Ok(match shape_input(ty) {
            ShapeInput::Bool => Shape::Bool,
            ShapeInput::Scalar(scalar) => Shape::Scalar(scalar),
            ShapeInput::Tag(declaration) => Shape::Tag(declaration),
            ShapeInput::Option(payload) => {
                let child = self.child(payload, DomainStep::Present)?;
                retain::<super::Arm>(&mut self.retained, 2)?;
                retain::<FieldInput<'_>>(&mut self.retained, 1)?;
                retain::<Field>(&mut self.retained, 1)?;
                let field =
                    self.builder
                        .field(FieldInput::BuiltinPayload(0), child, Presence::Required)?;
                Shape::Sum {
                    declaration: SumDeclaration::Option,
                    arms: Box::new([
                        self.builder.arm(0, Box::new([]))?,
                        self.builder.arm(1, Box::new([field]))?,
                    ]),
                }
            }
            ShapeInput::Composite(key) => {
                match self.nominal(self.declarations.exact_identities(), key)? {
                    (
                        Nominal::Product(ProductDeclaration::Record(declaration), fields),
                        NominalOrigin::ModelRecord,
                    ) => self.record_family(key, declaration, fields)?,
                    (Nominal::Product(declaration, fields), NominalOrigin::ClosedProduct) => {
                        Shape::Product {
                            declaration,
                            fields: self.fields(fields, self.position)?,
                        }
                    }
                    (Nominal::Sum(declaration, members), NominalOrigin::Union(original)) => {
                        self.source_union(declaration, members, original)?
                    }
                    (
                        Nominal::Sum(SumDeclaration::Union(declaration), members),
                        NominalOrigin::ModelUnion(original),
                    ) => self.model_union(declaration, members, original)?,
                    _ => return Err(missing().into()),
                }
            }
            ShapeInput::Collection(domain) => Shape::Seq {
                elem: self.child(domain.element(), DomainStep::Element)?,
                size: size(domain.bound()),
                order: domain.kind().into(),
            },
            ShapeInput::Map(domain) => Shape::Map {
                key: self.child(domain.key(), DomainStep::Key)?,
                val: self.child(domain.values(), DomainStep::Value)?,
                size: size(domain.bound()),
            },
            ShapeInput::Text(profile) => self.sequence(
                ScalarLaw::Unicode(UnicodeProfile::Text(profile)),
                CardinalityBound::new(profile.min(), profile.max())
                    .map(Size::Finite)
                    .map_err(|_| missing())?,
            )?,
            ShapeInput::String => {
                self.sequence(ScalarLaw::Unicode(UnicodeProfile::Raw), Size::Mathematical)?
            }
            ShapeInput::Bytes => self.sequence(ScalarLaw::Octet, Size::Mathematical)?,
            ShapeInput::Json => self.json(id)?,
            ShapeInput::Ref(target) => {
                let domain = if self.position.is_none() {
                    self.reference_source
                        .map(|source| source.with_target(target))
                } else {
                    None
                };
                let domain = match domain {
                    Some(domain) => domain,
                    None => self
                        .declarations
                        .reference(self.site(ty))?
                        .filter(|domain| domain.target() == target)
                        .ok_or_else(missing)?,
                };
                Shape::Ref(domain)
            }
            ShapeInput::Population(cap) => {
                if self.position.is_none()
                    && self
                        .read
                        .binding()
                        .and_then(ReadBinding::population)
                        .is_some()
                {
                    let domain = self
                        .declarations
                        .named_population(self.site(ty))?
                        .ok_or_else(missing)?;
                    self.population_shape(domain.population(), domain.target(), cap, |work| {
                        work.finish(Shape::Ref(domain))
                    })?
                } else {
                    let (object, key) = self
                        .declarations
                        .population(self.site(ty))?
                        .ok_or_else(missing)?;
                    let ValueType::Reference(target) = object else {
                        return Err(missing().into());
                    };
                    self.population_shape(key, target, cap, |work| {
                        work.child(object, DomainStep::PopulationObject)
                    })?
                }
            }
        })
    }

    fn population_shape(
        &mut self,
        key: &'a PopulationId,
        target: &EffectiveId,
        capacity: Option<u64>,
        object: impl FnOnce(&mut Self) -> Result<'a, ShapeId>,
    ) -> Result<'a, Shape<'a>> {
        let objects = self.population_objects(key, target)?;
        let relationships = self.population_relationships(key, target)?;
        Ok(Shape::Population {
            object: object(self)?,
            cap: size(
                capacity
                    .map(|max| CardinalityBound::new(0, max).expect("valid population capacity")),
            ),
            key,
            observation: self.declarations.population_observation(key),
            objects,
            relationships,
        })
    }

    fn population_relationships(
        &mut self,
        key: &PopulationId,
        target: &EffectiveId,
    ) -> Result<'a, Box<[PopulationRelationship<'a>]>> {
        let declarations = self.declarations;
        let mut relationships = Vec::new();
        declarations.population_relationships(
            self.read.occurrence(),
            key,
            target,
            &mut |declaration, complete, links| {
                let mut projected = Vec::new();
                for link in links {
                    self.bounds.poll()?;
                    retain::<RelationshipLink<'_>>(&mut self.retained, 1)?;
                    push(&mut projected, link, &mut self.scratch, self.storage)?;
                }
                if complete.is_none() && !projected.is_empty() {
                    return Err(Diagnostic::new(DiagnosticCode::InvalidProgram).into());
                }
                retain::<PopulationRelationship<'_>>(&mut self.retained, 1)?;
                push(
                    &mut relationships,
                    PopulationRelationship {
                        declaration,
                        complete,
                        links: projected.into_boxed_slice(),
                    },
                    &mut self.scratch,
                    self.storage,
                )?;
                Ok(())
            },
        )?;
        Ok(relationships.into_boxed_slice())
    }

    fn population_objects(
        &mut self,
        key: &PopulationId,
        target: &EffectiveId,
    ) -> Result<'a, Box<[PopulationObject<'a>]>> {
        let declarations = self.declarations;
        let mut objects = Vec::new();
        let population = self.position(DomainStep::PopulationObject, self.position)?;
        declarations.population_objects(
            self.read.occurrence(),
            key,
            target,
            &mut |concrete, fields| {
                self.bounds.poll()?;
                let position =
                    self.position(DomainStep::ConcreteObject(concrete), Some(population))?;
                let mut projected = Vec::new();
                for field in fields {
                    retain::<Field>(&mut self.retained, 1)?;
                    retain::<FieldInput<'_>>(&mut self.retained, 1)?;
                    let field = self.field(field?, Some(position))?;
                    push(&mut projected, field, &mut self.scratch, self.storage)?;
                }
                retain::<PopulationObject<'_>>(&mut self.retained, 1)?;
                push(
                    &mut objects,
                    PopulationObject {
                        concrete,
                        fields: projected.into_boxed_slice(),
                    },
                    &mut self.scratch,
                    self.storage,
                )?;
                Ok(())
            },
        )?;
        Ok(objects.into_boxed_slice())
    }

    fn nominal<'id>(
        &self,
        identities: &'id SelectedExactIdentities,
        key: &NodeKey,
    ) -> Result<'a, (Nominal<'a>, NominalOrigin<'id>)> {
        let missing = || Diagnostic::new(DiagnosticCode::MissingMember);
        let invalid = || Diagnostic::new(DiagnosticCode::InvalidProgram);
        let nominal = self.declarations.nominal(key).ok_or_else(missing)?;
        let declaration = match nominal {
            Nominal::Product(
                ProductDeclaration::Record(declaration) | ProductDeclaration::Tuple(declaration),
                _,
            )
            | Nominal::Sum(SumDeclaration::Union(declaration), _) => declaration,
            Nominal::Sum(
                SumDeclaration::Option | SumDeclaration::Json | SumDeclaration::RecordFamily(_),
                _,
            ) => return Err(invalid().into()),
        };
        self.builder.require_origin(declaration)?;
        for row in identities.source_record_rows() {
            self.bounds.poll()?;
            if &row.record_key == key {
                let Nominal::Product(ProductDeclaration::Record(declaration), fields) = nominal
                else {
                    return Err(invalid().into());
                };
                if declaration.site().role != CheckedOccurrenceRole::Declaration
                    || declaration.package().structural_key(declaration.node())
                        != Some(&row.structural_node)
                    || fields.len() != row.members.len()
                {
                    return Err(invalid().into());
                }
                for (position, (field, original)) in fields.iter().zip(&row.members).enumerate() {
                    self.bounds.poll()?;
                    let correct_type = original.value_type.as_deref().map_or_else(
                        || {
                            matches!(field.ty, ValueType::ClockReference)
                                && original.collections.is_empty()
                        },
                        |original_type| original_type == field.ty,
                    );
                    let presence = match original.presence {
                        filament_exact::Presence::Required => Presence::Required,
                        filament_exact::Presence::Optional => Presence::OptionalNullable,
                    };
                    if !correct_type
                        || field.presence != presence
                        || !matches!(field.identity,
                        FieldInput::Named { declaration: owner, name, position: ordinal }
                            if owner.same(declaration) && name == original.admitted_name.as_ref()
                                && ordinal as usize == position)
                    {
                        return Err(invalid().into());
                    }
                }
                // The checked source grammar gives record declarations only
                // fields. Inherited by-value records come from selected models.
                return Ok((nominal, NominalOrigin::ClosedProduct));
            }
        }
        for row in identities.source_tuple_rows() {
            self.bounds.poll()?;
            if &row.type_handle == key {
                let Nominal::Product(ProductDeclaration::Tuple(declaration), fields) = nominal
                else {
                    return Err(invalid().into());
                };
                if declaration.site().role != CheckedOccurrenceRole::Declaration
                    || declaration.package().structural_key(declaration.node())
                        != Some(&row.structural_node)
                    || fields.len() != row.positions.len()
                {
                    return Err(invalid().into());
                }
                for (field, original) in fields.iter().zip(&row.positions) {
                    self.bounds.poll()?;
                    if field.presence != Presence::Required
                        || !matches!(field.identity, FieldInput::Position { declaration: owner, position }
                            if owner.same(declaration) && u64::from(position) == original.ordinal)
                        || !original.value_type.as_deref().map_or_else(
                            || {
                                original.collections.is_empty()
                                    && matches!(field.ty, ValueType::ClockReference)
                            },
                            |original| original == field.ty,
                        )
                    {
                        return Err(invalid().into());
                    }
                }
                return Ok((nominal, NominalOrigin::ClosedProduct));
            }
        }
        for row in identities.source_union_rows() {
            self.bounds.poll()?;
            if &row.type_handle == key {
                let Nominal::Sum(SumDeclaration::Union(declaration), arms) = nominal else {
                    return Err(invalid().into());
                };
                self.admit_source_union(declaration, arms, row)?;
                return Ok((nominal, NominalOrigin::Union(row)));
            }
        }
        if let Some(row) = identities.model_union_row(declaration.node()) {
            let Nominal::Sum(SumDeclaration::Union(declaration), arms) = nominal else {
                return Err(invalid().into());
            };
            self.admit_model_union(identities, declaration, key, arms, row)?;
            return Ok((nominal, NominalOrigin::ModelUnion(row)));
        }
        for row in identities.declaration_rows() {
            self.bounds.poll()?;
            if !matches!(&row.exact_identity, SelectedExactIdentity::Record(original) if original == key)
            {
                continue;
            }
            let Nominal::Product(ProductDeclaration::Record(declaration), fields) = nominal else {
                return Err(invalid().into());
            };
            if declaration.site().role != CheckedOccurrenceRole::Generated
                || !matches!(
                    &declaration.original().owner,
                    Some(CheckedNodeOwner::Model { identity, node })
                        if identity == &row.selected_document && node == &row.original_identity
                )
                || declaration.package().structural_key(declaration.node())
                    != Some(&row.structural_node)
            {
                return Err(invalid().into());
            }
            let projected = declaration
                .package()
                .project_exact_type_bounded(
                    declaration.node(),
                    identities,
                    self.bounds,
                    self.storage,
                )
                .map_err(|error| match error {
                    ExactTypeProjectionBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
                    ExactTypeProjectionBoundedError::Refused(_) => {
                        ProofRefusal::Admission(invalid())
                    }
                })?;
            let original = projected.record_view().ok_or_else(missing)?;
            self.model_record_fields(declaration, fields, original)?;
            return Ok((nominal, NominalOrigin::ModelRecord));
        }
        Err(missing().into())
    }

    fn model_record_fields(
        &self,
        declaration: Occurrence<'a>,
        fields: &[DeclaredField<'a>],
        original: &SelectedRecordView,
    ) -> Result<'a, ()> {
        let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, declaration);
        if original.fields().len() != fields.len() {
            return Err(invalid().into());
        }
        let mut previous = None;
        for (position, field) in fields.iter().enumerate() {
            self.bounds.poll()?;
            let FieldInput::Named {
                declaration: owner,
                name,
                position: ordinal,
            } = field.identity
            else {
                return Err(invalid().into());
            };
            if !owner.same(declaration) || ordinal as usize != position {
                return Err(invalid().into());
            }
            let mut found = None;
            for declared in original.fields() {
                self.bounds.poll()?;
                if declared.name() == name {
                    found = Some(declared);
                    break;
                }
            }
            let declared = found.ok_or_else(invalid)?;
            // Native Exact record slots use each effective field's original
            // declaration key, including inherited fields and redefinitions.
            if previous.is_some_and(|previous| previous >= declared.ir_identity()) {
                return Err(invalid().into());
            }
            previous = Some(declared.ir_identity());
            let presence = match declared.presence() {
                filament_exact::Presence::Required => Presence::Required,
                filament_exact::Presence::Optional => Presence::OptionalNullable,
            };
            if field.ty != declared.value_type() || field.presence != presence {
                return Err(invalid().into());
            }
        }
        Ok(())
    }

    fn record_family(
        &mut self,
        original: &NodeKey,
        declaration: Occurrence<'a>,
        fields: &'a [DeclaredField<'a>],
    ) -> Result<'a, Shape<'a>> {
        if self.exact_map_slot(self.position) {
            return Ok(Shape::Product {
                declaration: ProductDeclaration::Record(declaration),
                fields: self.fields(fields, self.position)?,
            });
        }
        let mut descendants = Vec::new();
        let complete = self.declarations.record_descendants(
            original,
            self.bounds,
            self.storage,
            &mut |descendant| {
                self.bounds.poll()?;
                if &descendant == original {
                    return Err(Diagnostic::at(DiagnosticCode::DuplicateMember, declaration).into());
                }
                for previous in &descendants {
                    self.bounds.poll()?;
                    if previous == &descendant {
                        return Err(
                            Diagnostic::at(DiagnosticCode::DuplicateMember, declaration).into()
                        );
                    }
                }
                push(
                    &mut descendants,
                    descendant,
                    &mut self.scratch,
                    self.storage,
                )?;
                Ok(())
            },
        )?;
        if !complete {
            return Err(Diagnostic::at(DiagnosticCode::MissingMember, declaration).into());
        }
        if descendants.is_empty() {
            return Ok(Shape::Product {
                declaration: ProductDeclaration::Record(declaration),
                fields: self.fields(fields, self.position)?,
            });
        }

        let members = descendants
            .len()
            .checked_add(1)
            .ok_or_else(|| Diagnostic::new(DiagnosticCode::Capacity))?;
        retain::<super::Arm>(&mut self.retained, members)?;
        let mut arms = Vec::new();
        let initial = self.record_arm(0, original.clone(), fields)?;
        push(&mut arms, initial, &mut self.scratch, self.storage)?;
        for (index, key) in descendants.into_iter().enumerate() {
            self.bounds.poll()?;
            let position = u32::try_from(index + 1)
                .map_err(|_| Diagnostic::at(DiagnosticCode::Capacity, declaration))?;
            let (Nominal::Product(ProductDeclaration::Record(_), fields), _) =
                self.nominal(self.declarations.exact_identities(), &key)?
            else {
                return Err(Diagnostic::at(DiagnosticCode::InvalidProgram, declaration).into());
            };
            let arm = self.record_arm(position, key, fields)?;
            push(&mut arms, arm, &mut self.scratch, self.storage)?;
        }
        Ok(Shape::Sum {
            declaration: SumDeclaration::RecordFamily(declaration),
            arms: arms.into_boxed_slice(),
        })
    }

    fn record_arm(
        &mut self,
        tag: u32,
        key: NodeKey,
        fields: &'a [DeclaredField<'a>],
    ) -> Result<'a, super::Arm> {
        let position = self.position(DomainStep::Alternative(tag), self.position)?;
        let fields = self.fields(fields, Some(position))?;
        let mut arm = self.builder.arm(tag, fields)?;
        arm.record = Some(key);
        Ok(arm)
    }

    fn sequence(&mut self, scalar: ScalarLaw<'a>, size: Size) -> Result<'a, Shape<'a>> {
        let elem = self.finish(Shape::Scalar(scalar))?;
        Ok(Shape::Seq {
            elem,
            size,
            order: Order::Sequence,
        })
    }

    fn finish(&mut self, shape: Shape<'a>) -> Result<'a, ShapeId> {
        let id = self.reserve_shape()?;
        self.builder.define_shape(id, shape)?;
        Ok(id)
    }

    fn reserve_shape(&mut self) -> Result<'a, ShapeId> {
        retain::<Shape<'_>>(&mut self.retained, 1)?;
        retain::<Option<&ValueType>>(&mut self.retained, 1)?;
        Ok(self.builder.reserve_shape()?)
    }

    fn json(&mut self, value: ShapeId) -> Result<'a, Shape<'a>> {
        retain::<super::Arm>(&mut self.retained, 6)?;
        retain::<Field>(&mut self.retained, 5)?;
        retain::<FieldInput<'_>>(&mut self.retained, 5)?;
        let text = self.sequence(ScalarLaw::Unicode(UnicodeProfile::Raw), Size::Mathematical)?;
        let key = self.finish(text)?;
        let object = self.finish(Shape::Map {
            key,
            val: value,
            size: Size::Mathematical,
        })?;
        let array = self.finish(Shape::Seq {
            elem: value,
            order: Order::Sequence,
            size: Size::Mathematical,
        })?;
        let number = self.finish(Shape::Scalar(ScalarLaw::JsonAtom))?;
        let boolean = self.finish(Shape::Bool)?;
        let mut arms = vec![self.builder.arm(0, Box::new([]))?];
        for (position, shape) in [(1, boolean), (2, number), (3, key), (4, array), (5, object)] {
            let field =
                self.builder
                    .field(FieldInput::BuiltinPayload(0), shape, Presence::Required)?;
            arms.push(self.builder.arm(position, Box::new([field]))?);
        }
        Ok(Shape::Sum {
            declaration: SumDeclaration::Json,
            arms: arms.into_boxed_slice(),
        })
    }
}

fn size(bound: Option<CardinalityBound>) -> Size {
    bound.map_or(Size::Mathematical, Size::Finite)
}

fn retain<T>(lease: &mut StorageLease, count: usize) -> std::result::Result<(), Stop> {
    let bytes = (std::mem::size_of::<T>() as u128) * count as u128 + u128::from(lease.bytes());
    let bytes = u64::try_from(bytes).map_err(|_| {
        Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        })
    })?;
    lease.resize(bytes)
}

pub(crate) fn copy_member(
    member: &UnionMember,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> std::result::Result<UnionMember, Stop> {
    let name = member.identifier();
    let _scratch = storage.reserve(name.len() as u64)?;
    let mut copy = String::new();
    copy.try_reserve_exact(name.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: name.len(),
        })
    })?;
    for character in name.chars() {
        bounds.poll()?;
        copy.push(character);
    }
    UnionMember::construct(member.declaration().clone(), copy, bounds, storage)
}
