// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 "Observation admission": the bare route's admission of a current
//! snapshot, over the type environment the package's own reads give.

use std::collections::BTreeMap;

use filament_checked::model::domain_package::DomainPackageRef;
use filament_contract_model::CheckedTerm;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeOwner, CheckedOccurrenceRole, CheckedPackageV2, RequirementItemRow,
    RequirementRecord, SelectedExactIdentities, SelectedExactIdentity,
};
use filament_exact::{
    Bounds, CardinalityBound, CollectionKind, CollectionType, EffectiveId, Integer,
    IntegerInterval, PopulationId, Stop, StorageBudget, UniverseId, ValueType,
};
use filament_semantic_value::admission::{AdmissionRecord, ObservationAdmission};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::{FieldDeclaration, ObjectTypeDeclaration};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, RelationshipDirection as ModelDirection,
    RelationshipEnd as ModelRelationshipEnd, ValueTypeRef,
};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_current_snapshot, admit_native_snapshot, admit_prepared_snapshot,
    write_environment_candidate, AdmissionFailure, DocumentRef, EnvironmentPopulation,
    EnvironmentRelationship, NativeFieldReference, NativeSnapshotCandidate, Observation,
    ObservationLimits,
};
use fsl_semantics::model::StopRecord;
use ix_trace_rs::implements;

use super::BarePackage;
use crate::AdmittedProtocolObservation;
use fsl_proof_ir::shape::{
    Declarations, DeclaredField, DomainSite, FieldInput, Nominal, PopulationObservation,
    PopulationSnapshot, Presence, ReferenceDomain, ReferenceTypeCatalog, RelationshipDeclaration,
    RelationshipDirection, RelationshipEnd, RelationshipLink, RelationshipMultiplicity,
};
use fsl_proof_ir::term::{
    prepare_member, Bounds as ProofBounds, CallResult, Diagnostic, DiagnosticCode, FieldId,
    Invocation, MemberOrigin, MemberSource, Occurrence, PreparedMember, Program, ProofRefusal,
    ReadSite, ShapeId,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::PopulationProvenance;

/// A loan from the original snapshot admission for a prepared proof member.
#[derive(Clone, Copy, Debug)]
pub struct ProofObservation<'a> {
    package: &'a CheckedPackageV2,
    observation: &'a AdmittedProtocolObservation<'static>,
    prepared: &'a PreparedProtocolModel,
}

/// Reconstructed rows for checked admission as a separate snapshot.
#[derive(Clone, Copy, Debug)]
pub struct ProofSnapshotCandidate<'a> {
    /// Listed populations, their completeness and their object field forms.
    pub populations: &'a [EnvironmentPopulation],
    /// Listed navigation relationships and their population-qualified ends.
    pub relationships: &'a [EnvironmentRelationship<'a>],
}

/// Read-only candidate rows joined to their original proof snapshot.
#[derive(Clone, Copy, Debug)]
pub struct ProofPopulationSnapshot<'a> {
    original: ProofObservation<'a>,
    candidate: &'a AdmittedProtocolObservation<'static>,
}

/// The sealed population execution scope of one original checked member.
#[derive(Clone, Copy, Debug)]
pub struct ProofPopulationScope<'a> {
    observation: ProofObservation<'a>,
    member: Occurrence<'a>,
    requirement: &'a RequirementItemRow,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

/// A field owned by the exact prepared object type's original slot table.
#[derive(Clone, Debug)]
pub struct ProofPopulationField {
    fields: std::sync::Arc<Vec<fsl_semantics::model::state::StateField>>,
    position: usize,
}

impl ProofPopulationField {
    /// The actual field declaration key, including its original type owner.
    pub fn declaration(&self) -> &filament_checked::key::DeclarationKey {
        &self.fields[self.position].key
    }
}

impl<'a> ProofPopulationScope<'a> {
    /// The original admitted proof observation.
    pub fn observation(self) -> ProofObservation<'a> {
        self.observation
    }

    /// The original proof's evaluation and storage owners.
    pub fn execution(self) -> (&'a Bounds, &'a StorageBudget) {
        (self.bounds, self.storage)
    }

    /// The original document's relationship instance ceiling, when that
    /// observation came from a provision with an explicit value ceiling.
    pub fn relationship_rows(self) -> Option<u64> {
        self.observation
            .original()
            .snapshot_limits()
            .map(|limits| limits.values_per_document)
    }

    /// Whether a program uses the original member, exact execution owners
    /// and exact snapshot field owner for every population it projects.
    pub fn owns_program(self, program: &Program<'_>) -> bool {
        self.owns_member(program)
            && program.shapes().iter().all(|shape| match shape {
                fsl_proof_ir::shape::Shape::Population { observation, .. } => observation
                    .is_some_and(|population| self.observation.owns_population(population)),
                _ => true,
            })
    }

    fn owns_member(self, program: &Program<'_>) -> bool {
        let original = program.original();
        std::ptr::eq(self.member.package(), original.package())
            && std::ptr::eq(self.member.original(), original.original())
            && std::ptr::eq(self.member.site(), original.site())
            && program
                .requirement()
                .is_some_and(|requirement| std::ptr::eq(requirement, self.requirement))
            && program.uses_execution_scope(self.bounds, self.storage)
    }

    /// Join a sealed population field to the original effective model's
    /// declaration key at the exact same slot.
    ///
    /// # Errors
    /// The original model's field owner failure or caller stop.
    #[implements("FSpec-FR-840-AC-5")]
    pub fn field_declaration(
        self,
        program: &Program<'_>,
        population: ShapeId,
        concrete: &EffectiveId,
        field: FieldId,
    ) -> Result<Option<ProofPopulationField>, AdmissionFailure> {
        self.bounds.poll()?;
        if !self.owns_member(program) {
            return Ok(None);
        }
        let Some(fsl_proof_ir::shape::Shape::Population {
            observation: Some(original),
            objects,
            ..
        }) = program.shape(population)
        else {
            return Ok(None);
        };
        if !self.observation.owns_population(*original) {
            return Ok(None);
        }
        let Some(FieldInput::ObjectAttribute { name, position, .. }) =
            program.field_identity(field)
        else {
            return Ok(None);
        };
        let position = position as usize;
        let mut selected = false;
        for object in objects {
            self.bounds.poll()?;
            if object.concrete() == concrete {
                selected = object
                    .fields()
                    .get(position)
                    .is_some_and(|slot| slot.name() == field);
                break;
            }
        }
        if !selected {
            return Ok(None);
        }
        let model = self.observation.prepared.model();
        let Some(owner) = model.declaration_key_with_work(concrete, &mut |_| self.bounds.poll())?
        else {
            return Ok(None);
        };
        let Some(fields) = model.fields_shared(owner, self.bounds, self.storage)? else {
            return Ok(None);
        };
        if fields
            .get(position)
            .is_some_and(|original| original.name == name)
        {
            return Ok(Some(ProofPopulationField { fields, position }));
        }
        Ok(None)
    }
}

impl<'a> ProofObservation<'a> {
    /// The exact prepared observation. A second admission of the same bytes
    /// is not the same loan.
    pub const fn original(self) -> &'a AdmittedProtocolObservation<'static> {
        self.observation
    }

    /// Whether another observation is this exact admitted instance.
    pub fn same(self, other: &AdmittedProtocolObservation<'static>) -> bool {
        std::ptr::eq(self.observation, other)
    }

    /// Whether this population's fields belong to the exact original
    /// snapshot admitted for this proof.
    pub fn owns_population(self, population: PopulationObservation<'_>) -> bool {
        population.has_field_owner(self.observation.population_values())
    }

    /// Join a candidate admitted through this exact prepared model to its
    /// original proof snapshot. The transport checks the original field
    /// owner again at each population occurrence.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn candidate_rows(
        self,
        candidate: &'a AdmittedProtocolObservation<'static>,
    ) -> Option<ProofPopulationSnapshot<'a>> {
        (candidate.is_for_preparation(&self.prepared.instance)
            && candidate.model_selection() == self.observation.model_selection())
        .then_some(ProofPopulationSnapshot {
            original: self,
            candidate,
        })
    }

    /// Borrow the selected proof member together with this exact observation.
    pub fn member<Job, Snapshot, Abi>(
        self,
        original: &'a Job,
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Result<ObservedProofMember<'a, Job, Job::Declarations>, ProofRefusal<'a>>
    where
        Job: MemberSource<'a, Snapshot, Abi>,
    {
        if !std::ptr::eq(original.original().package(), self.package) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original.original()).into());
        }
        if original
            .execution_scope()
            .is_some_and(|(original_bounds, original_storage)| {
                !std::ptr::eq(bounds, original_bounds) || !std::ptr::eq(storage, original_storage)
            })
        {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original.original()).into());
        }
        let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original.original());
        let source = original.selection().ok_or_else(missing)?;
        let requirement = match source {
            MemberOrigin::Requirement(requirement) => requirement,
            MemberOrigin::Invariant(member) => member.requirement(),
            MemberOrigin::Function(_) => return Err(missing().into()),
        };
        Ok(ObservedProofMember {
            original,
            source,
            domains: ObservedDeclarations {
                original: self,
                requirement,
                declarations: original.declarations(),
                bounds,
                storage,
            },
        })
    }

    /// Borrow the original binding of a checked population projection.
    pub fn population(self, key: &PopulationKey) -> Option<&'a PopulationProvenance> {
        let environment = self.observation.environment();
        environment.population_provenance(environment.population_node(key)?)
    }

    /// Borrow a typed reference domain independently of current liveness.
    #[implements("FSpec-FR-840-AC-5")]
    pub fn reference(
        self,
        key: &PopulationKey,
        target: &'a EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ReferenceDomain<'a>>, Stop> {
        let Some(binding) = self.population(key) else {
            return Ok(None);
        };
        let domain = ReferenceDomain::project_members(
            target,
            binding.population_id(),
            binding.member_types(),
            self.prepared,
        );
        let types = self.prepared.model().type_environment();
        for (member, _) in binding.member_types() {
            bounds.poll()?;
            if target == member
                || types.conforms(target, member, bounds, storage)?
                || types.conforms(member, target, bounds, storage)?
            {
                return Ok(Some(domain));
            }
        }
        // The declared types can also share an admitted concrete descendant.
        let mut compatible = false;
        let complete = domain.visit_concrete_members(bounds, storage, |_, _| {
            compatible = true;
            Ok(())
        })?;
        Ok((complete && compatible).then_some(domain))
    }

    /// Visit the original population-qualified concrete type and universe
    /// combinations that can conform to a relationship end. Empty and
    /// unlisted populations contribute their declaration identities.
    ///
    /// False indicates that the original owner could not enumerate its
    /// complete concrete type catalog.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn visit_endpoint_references(
        self,
        target: &'a EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut visit: impl FnMut(
            &'a filament_checked::key::DeclarationKey,
            &'a EffectiveId,
            &'a UniverseId,
        ) -> Result<(), Stop>,
    ) -> Result<bool, Stop> {
        let environment = self.observation.environment();
        for binding in environment.retained_population_provenance() {
            bounds.poll()?;
            let domain = ReferenceDomain::project_members(
                target,
                binding.population_id(),
                binding.member_types(),
                self.prepared,
            );
            let complete =
                domain.visit_concrete_members(bounds, storage, |concrete, universe| {
                    visit(binding.declaration(), concrete, universe)
                })?;
            if !complete {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Visit each original population universe usable by an admitted clock
    /// place. The selected declarations determine order, including unlisted
    /// populations and shared universes.
    ///
    /// # Errors
    /// The caller's stop or the visitor's first refusal.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn visit_clock_universes(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut visit: impl FnMut(&'a UniverseId) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        use fsl_foundation::eval_storage::{LeasedVec, BUILDER_BYTES_SETTING};
        use fsl_foundation::exec::StorageOwner;

        let owner = StorageOwner::new(storage.clone(), BUILDER_BYTES_SETTING);
        let mut seen = LeasedVec::new(&owner)?;
        let environment = self.observation.environment();
        for population in environment.retained_population_provenance() {
            bounds.poll()?;
            for (_, universe) in population.member_types() {
                bounds.poll()?;
                let mut recorded = false;
                for &previous in seen.as_slice() {
                    bounds.poll()?;
                    if previous == universe {
                        recorded = true;
                        break;
                    }
                }
                if !recorded {
                    seen.push(universe)?;
                    visit(universe)?;
                }
            }
        }
        Ok(())
    }

    fn scoped_population(
        self,
        site: DomainSite<'_, 'a>,
        requirement: &'a RequirementItemRow,
        identities: &SelectedExactIdentities,
        target: Option<&EffectiveId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<&'a PopulationProvenance>, ProofRefusal<'a>> {
        let read = site.read().occurrence();
        let invalid = || Diagnostic::at(DiagnosticCode::ForeignOwner, read);
        if !std::ptr::eq(read.package(), self.package) {
            return Err(invalid().into());
        }
        let Some(RequirementRecord::OperationContract(scope)) = &requirement.record else {
            return Ok(None);
        };
        let model = self.prepared.model();
        let mut selected = None;
        for binding in self
            .observation
            .environment()
            .retained_population_provenance()
        {
            bounds.poll()?;
            let Some(domain) = model.population_domain_for_declaration(binding.declaration())
            else {
                continue;
            };
            if let Some(target) = target {
                let mut covered = false;
                for (member, _) in binding.member_types() {
                    bounds.poll()?;
                    if target == member || model.types.conforms(target, member, bounds, storage)? {
                        covered = true;
                        break;
                    }
                }
                if !covered {
                    continue;
                }
            }
            let member_type = domain.object();
            let mut scoped = false;
            for original in &scope.populations {
                bounds.poll()?;
                if usize::try_from(original.ordinal).ok() != Some(domain.ordinal()) {
                    continue;
                }
                let Some(member) = self.package.structural_key(&original.member_type) else {
                    continue;
                };
                for witness in identities.declaration_rows() {
                    bounds.poll()?;
                    if &witness.structural_node == member
                        && matches!(&witness.exact_identity,
                        SelectedExactIdentity::Object(identity) if identity == &member_type)
                    {
                        scoped = true;
                        break;
                    }
                }
                if scoped {
                    break;
                }
            }
            if scoped && selected.replace(binding).is_some() {
                return Err(Diagnostic::at(DiagnosticCode::DuplicateMember, read).into());
            }
        }
        Ok(selected)
    }
}

fn population_observation<'a>(
    observation: &'a AdmittedProtocolObservation<'static>,
    key: &PopulationId,
) -> Option<PopulationObservation<'a>> {
    let environment = observation.environment();
    let binding = environment.population_provenance(key.node())?;
    let key = binding.declaration().node.as_str();
    Some(
        PopulationObservation::project(
            environment.population_members_by_declaration(key)?,
            environment.population_completeness().get(key).copied()?,
        )
        .with_values(observation.population_values()),
    )
}

impl PopulationSnapshot for ProofPopulationSnapshot<'_> {
    fn population<'a>(
        &'a self,
        key: &PopulationId,
        original: PopulationObservation<'_>,
    ) -> Option<PopulationObservation<'a>> {
        if !self.original.owns_population(original) {
            return None;
        }
        population_observation(self.candidate, key)
    }

    fn relationship<'a>(
        &'a self,
        declaration: RelationshipDeclaration<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
        visit: &mut dyn FnMut(
            Option<bool>,
            &mut dyn Iterator<Item = RelationshipLink<'a>>,
        ) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        let model = self.original.prepared.model();
        for original in model.relationship_declarations() {
            bounds.poll()?;
            if original.key.package == declaration.package && original.key.node == declaration.node
            {
                return observed_relationship(
                    self.candidate.environment(),
                    &original.key,
                    bounds,
                    storage,
                    visit,
                );
            }
        }
        visit(None, &mut std::iter::empty())
    }
}

fn observed_relationship<'a, E: From<Stop>>(
    environment: &'a fsl_semantics::model::object_environment::ObjectEnvironment,
    original: &filament_checked::key::DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut visit: impl FnMut(Option<bool>, &mut dyn Iterator<Item = RelationshipLink<'a>>) -> Result<(), E>,
) -> Result<(), E> {
    let Some(extents) = environment.extents() else {
        return visit(None, &mut std::iter::empty());
    };
    if let Some(extent) = extents.document_extent(original, bounds)? {
        let mut links = extent.links().map(|link| RelationshipLink {
            ends: link.ends,
            positions: [link.positions.source, link.positions.target],
            authored_populations: Some(link.authored.map(|end| end.population)),
        });
        return visit(Some(extent.complete()), &mut links);
    }
    if let Some(extent) = extents.observed_extent(original, bounds, storage)? {
        let mut links = extent.links().map(|link| RelationshipLink {
            ends: [link.source, link.target],
            positions: [link.positions.source, link.positions.target],
            authored_populations: None,
        });
        return visit(Some(extent.complete()), &mut links);
    }
    visit(None, &mut std::iter::empty())
}

/// An original checked proof member borrowing the same admitted observation
/// through preparation, material construction and confirmation.
pub struct ObservedProofMember<'a, Job, D> {
    original: &'a Job,
    source: MemberOrigin<'a>,
    domains: ObservedDeclarations<'a, D>,
}

impl<'a, Job, D> ObservedProofMember<'a, Job, D> {
    /// The exact selected job.
    pub const fn job(&self) -> &'a Job {
        self.original
    }

    /// The original observation rather than a second snapshot selection.
    pub const fn observation(&self) -> ProofObservation<'a> {
        self.domains.original
    }
}

impl<'a, Job, Snapshot, Abi> MemberSource<'a, Snapshot, Abi>
    for ObservedProofMember<'a, Job, Job::Declarations>
where
    Job: MemberSource<'a, Snapshot, Abi>,
{
    type Declarations = ObservedDeclarations<'a, Job::Declarations>;

    fn declarations(&self) -> &Self::Declarations {
        &self.domains
    }
    fn selection(&self) -> Option<MemberOrigin<'a>> {
        Some(self.source)
    }
    fn execution_scope(&self) -> Option<(&'a Bounds, &'a StorageBudget)> {
        Some((self.domains.bounds, self.domains.storage))
    }
    fn original(&self) -> Occurrence<'a> {
        self.original.original()
    }
    fn kind(&self) -> fsl_proof_ir::rule::RuleKind {
        self.original.kind()
    }
    fn bounds(&self) -> &ProofBounds {
        self.original.bounds()
    }
    fn reads(&self) -> &[ReadSite<'a>] {
        self.original.reads()
    }
    fn invocation(&self) -> &Invocation<'a, Snapshot, Abi> {
        self.original.invocation()
    }

    fn call_result_domain(&self, result: CallResult<'a>) -> Option<&'a ValueType> {
        self.original.call_result_domain(result)
    }

    fn has_observation(&self) -> bool {
        true
    }
}

impl<'a, Job, D> ObservedProofMember<'a, Job, D> {
    /// Borrow the exact checked execution scope for population material.
    pub fn population_scope<Snapshot, Abi>(&self) -> ProofPopulationScope<'a>
    where
        Job: MemberSource<'a, Snapshot, Abi, Declarations = D>,
        D: Declarations<'a>,
    {
        ProofPopulationScope {
            observation: self.domains.original,
            member: self.original.original(),
            requirement: self.domains.requirement,
            bounds: self.domains.bounds,
            storage: self.domains.storage,
        }
    }
}

/// Domain projection from the original observation of a selected proof member.
pub struct ObservedDeclarations<'a, D> {
    original: ProofObservation<'a>,
    requirement: &'a RequirementItemRow,
    declarations: &'a D,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'a, D: Declarations<'a>> Declarations<'a> for ObservedDeclarations<'a, D> {
    fn exact_identities(&self) -> &SelectedExactIdentities {
        self.declarations.exact_identities()
    }

    fn quantity_scope(
        &self,
        package: &'a CheckedPackageV2,
    ) -> Option<&'a fsl_proof_ir::shape::AdmittedUnitWorld<'a>> {
        if !std::ptr::eq(package, self.original.package) {
            return None;
        }
        self.declarations.quantity_scope(package)
    }

    fn type_environment(
        &self,
        package: &'a CheckedPackageV2,
    ) -> Option<&'a filament_semantic_value::declaration::TypeEnvironment> {
        std::ptr::eq(package, self.original.package)
            .then(|| self.original.prepared.model().type_environment())
    }

    fn inferred_type(
        &self,
        package: &'a CheckedPackageV2,
        subject: &CheckedNodeId,
    ) -> Option<&'a ValueType> {
        self.declarations.inferred_type(package, subject)
    }

    fn query_binder(
        &self,
        original: Occurrence<'a>,
        query: &'a CheckedTerm,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<&'a CheckedNodeId>, ProofRefusal<'a>> {
        crate::original_query_binder(original, query, bounds, storage)
    }

    fn query_binders(
        &self,
        original: Occurrence<'a>,
        query: &'a CheckedTerm,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_proof_ir::shape::QueryBinders<'a>, ProofRefusal<'a>> {
        crate::original_query_binders(original, query, bounds, storage)
    }

    fn nominal(&self, key: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
        self.declarations.nominal(key)
    }

    fn record_descendants(
        &self,
        ancestor: &filament_exact::NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
        visit: &mut dyn FnMut(filament_exact::NodeKey) -> Result<(), ProofRefusal<'a>>,
    ) -> Result<bool, ProofRefusal<'a>> {
        self.original
            .prepared
            .visit_record_descendants(ancestor, bounds, storage, visit)
    }

    fn reference(
        &self,
        site: DomainSite<'_, 'a>,
    ) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
        let ValueType::Reference(target) = site.domain() else {
            return Ok(None);
        };
        self.original
            .scoped_population(
                site,
                self.requirement,
                self.exact_identities(),
                Some(target),
                self.bounds,
                self.storage,
            )
            .map(|binding| {
                binding.map(|binding| {
                    ReferenceDomain::project_members(
                        target,
                        binding.population_id(),
                        binding.member_types(),
                        self.original.prepared,
                    )
                })
            })
    }

    fn population(
        &self,
        site: DomainSite<'_, 'a>,
    ) -> Result<Option<(&'a ValueType, &'a filament_exact::PopulationId)>, ProofRefusal<'a>> {
        let Some((object, id)) = self.declarations.population(site)? else {
            return Ok(None);
        };
        let ValueType::Reference(target) = object else {
            return Ok(None);
        };
        self.original
            .scoped_population(
                site,
                self.requirement,
                self.exact_identities(),
                Some(target),
                self.bounds,
                self.storage,
            )
            .map(|binding| {
                binding
                    .filter(|binding| binding.population_id() == id)
                    .filter(|binding| {
                        self.original
                            .prepared
                            .model()
                            .population_domain_for_declaration(binding.declaration())
                            .is_some_and(|domain| domain.object() == *target)
                    })
                    .map(|binding| (object, binding.population_id()))
            })
    }

    #[implements("FSpec-FR-840-AC-5", "FR-391-AC-7")]
    fn named_population(
        &self,
        site: DomainSite<'_, 'a>,
    ) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
        let read = site.read();
        let selected = read.occurrence();
        if !std::ptr::eq(selected.package(), self.original.package) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, selected).into());
        }
        let Some(population) = read
            .binding()
            .and_then(fsl_proof_ir::term::ReadBinding::population)
        else {
            return Ok(None);
        };
        if site.steps().next().is_some()
            || !matches!(site.domain(), ValueType::Population(Some(maximum)) if *maximum == population.maximum)
        {
            return Err(Diagnostic::at(DiagnosticCode::InvalidProgram, selected).into());
        }
        let Some(RequirementRecord::OperationContract(scope)) = &self.requirement.record else {
            return Ok(None);
        };
        let model = self.original.prepared.model();
        let environment = self.original.observation.environment();
        for binding in environment.retained_population_provenance() {
            self.bounds.poll()?;
            let declaration = binding.declaration();
            if declaration.package != population.model || declaration.node != population.population
            {
                continue;
            }
            let Some(domain) = model.population_domain_for_declaration(declaration) else {
                return Ok(None);
            };
            let target = domain.object();
            for original in &scope.populations {
                self.bounds.poll()?;
                if usize::try_from(original.ordinal).ok() != Some(domain.ordinal())
                    || original.maximum != Some(population.maximum)
                {
                    continue;
                }
                let Some(member) = self.original.package.structural_key(&original.member_type)
                else {
                    continue;
                };
                for witness in self.exact_identities().declaration_rows() {
                    self.bounds.poll()?;
                    if &witness.structural_node == member
                        && matches!(&witness.exact_identity, SelectedExactIdentity::Object(identity) if identity == &target)
                    {
                        let object = model.type_environment().object_type_ref(&target);
                        return Ok(object.map(|object| {
                            ReferenceDomain::project_members(
                                object.key_ref(),
                                binding.population_id(),
                                binding.member_types(),
                                self.original.prepared,
                            )
                        }));
                    }
                }
            }
            return Ok(None);
        }
        Ok(None)
    }

    fn population_observation(
        &self,
        identity: &filament_exact::PopulationId,
    ) -> Option<PopulationObservation<'a>> {
        population_observation(self.original.observation, identity)
    }

    fn population_objects(
        &self,
        selected: Occurrence<'a>,
        population: &PopulationId,
        target: &EffectiveId,
        visit: &mut dyn FnMut(
            &'a EffectiveId,
            &mut dyn Iterator<Item = Result<DeclaredField<'a>, ProofRefusal<'a>>>,
        ) -> Result<(), ProofRefusal<'a>>,
    ) -> Result<(), ProofRefusal<'a>> {
        if !std::ptr::eq(selected.package(), self.original.package) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, selected).into());
        }
        let missing = || Diagnostic::at(DiagnosticCode::MissingMember, selected);
        let environment = self.original.observation.environment();
        let population = environment
            .population_provenance(population.node())
            .ok_or_else(missing)?;
        let model = self.original.prepared.model();
        let types = model.type_environment();
        for object in types.object_types() {
            self.bounds.poll()?;
            let concrete = object.key_ref();
            if !self.population_contains_type(population, target, concrete)? {
                continue;
            }
            let original = model
                .declaration_key_with_work(concrete, &mut |_| self.bounds.poll())?
                .ok_or_else(missing)?;
            if model.is_abstract(original) {
                continue;
            }
            let attributes = types
                .attributes(concrete.checked_copy(self.bounds, self.storage)?)
                .ok_or_else(missing)?;
            let mut fields = attributes.iter().enumerate().map(|(position, attribute)| {
                self.bounds.poll()?;
                let owner = self.original_object_declaration(&attribute.owner(), selected)?;
                let field = attribute.field();
                let presence = match field.presence() {
                    filament_exact::Presence::Required => Presence::Required,
                    filament_exact::Presence::Optional => Presence::OptionalNullable,
                };
                Ok(DeclaredField {
                    identity: FieldInput::ObjectAttribute {
                        declaration: owner,
                        name: field.name(),
                        position: u32::try_from(position)
                            .map_err(|_| Diagnostic::at(DiagnosticCode::Capacity, selected))?,
                    },
                    ty: field.value_type(),
                    presence,
                })
            });
            visit(concrete, &mut fields)?;
        }
        Ok(())
    }

    fn population_relationships(
        &self,
        original: Occurrence<'a>,
        population: &PopulationId,
        target: &EffectiveId,
        visit: &mut dyn FnMut(
            RelationshipDeclaration<'a>,
            Option<bool>,
            &mut dyn Iterator<Item = RelationshipLink<'a>>,
        ) -> Result<(), ProofRefusal<'a>>,
    ) -> Result<(), ProofRefusal<'a>> {
        if !std::ptr::eq(original.package(), self.original.package) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }
        let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
        let environment = self.original.observation.environment();
        let population = environment
            .population_provenance(population.node())
            .ok_or_else(missing)?;
        let model = self.original.prepared.model();
        let types = model.type_environment();
        let mut work = |_| self.bounds.poll();
        for relationship in model.relationship_declarations() {
            self.bounds.poll()?;
            let Some(source) =
                model.type_identity_with_work(&relationship.source.type_identity, &mut work)?
            else {
                continue;
            };
            let Some(destination) =
                model.type_identity_with_work(&relationship.target.type_identity, &mut work)?
            else {
                continue;
            };
            if types.object_type_ref(source).is_none()
                || types.object_type_ref(destination).is_none()
            {
                continue;
            }
            let mut reachable = false;
            for object in types.object_types() {
                self.bounds.poll()?;
                let concrete = object.key_ref();
                if self.population_contains_type(population, target, concrete)?
                    && (types.conforms(concrete, source, self.bounds, self.storage)?
                        || types.conforms(concrete, destination, self.bounds, self.storage)?)
                {
                    reachable = true;
                    break;
                }
            }
            if !reachable {
                continue;
            }
            let declaration = RelationshipDeclaration {
                package: &relationship.key.package,
                node: &relationship.key.node,
                ends: [
                    relationship_end(&relationship.source, source),
                    relationship_end(&relationship.target, destination),
                ],
                direction: match relationship.direction {
                    ModelDirection::SourceToTarget => RelationshipDirection::SourceToTarget,
                    ModelDirection::TargetToSource => RelationshipDirection::TargetToSource,
                    ModelDirection::Bidirectional => RelationshipDirection::Bidirectional,
                    ModelDirection::Undirected => RelationshipDirection::Undirected,
                },
            };
            observed_relationship(
                environment,
                &relationship.key,
                self.bounds,
                self.storage,
                |complete, links| visit(declaration, complete, links),
            )?;
        }
        Ok(())
    }
}

impl<'a, D: Declarations<'a>> ObservedDeclarations<'a, D> {
    fn population_contains_type(
        &self,
        population: &PopulationProvenance,
        target: &EffectiveId,
        concrete: &EffectiveId,
    ) -> Result<bool, Stop> {
        let types = self.original.prepared.model().type_environment();
        if !types.conforms(concrete, target, self.bounds, self.storage)? {
            return Ok(false);
        }
        for (declared, _) in population.member_types() {
            self.bounds.poll()?;
            if types.conforms(concrete, declared, self.bounds, self.storage)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn original_object_declaration(
        &self,
        identity: &EffectiveId,
        selected: Occurrence<'a>,
    ) -> Result<Occurrence<'a>, ProofRefusal<'a>> {
        let package = self.original.package;
        let missing = || Diagnostic::at(DiagnosticCode::MissingMember, selected);
        let mut original = None;
        for row in self.exact_identities().declaration_rows() {
            self.bounds.poll()?;
            if matches!(&row.exact_identity, SelectedExactIdentity::Object(candidate) if candidate == identity)
            {
                original = Some(row);
                break;
            }
        }
        let original = original.ok_or_else(missing)?;
        for node in &package.resolved_graph().nodes {
            self.bounds.poll()?;
            if package.structural_key(&node.node_id) == Some(&original.structural_node) {
                let role = match &node.owner {
                    Some(CheckedNodeOwner::Model { identity, node })
                        if identity == &original.selected_document
                            && node == &original.original_identity =>
                    {
                        CheckedOccurrenceRole::Generated
                    }
                    Some(CheckedNodeOwner::Source { .. }) => CheckedOccurrenceRole::Declaration,
                    _ => return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, selected).into()),
                };
                let mut declarations = node
                    .occurrences
                    .iter()
                    .filter(|occurrence| occurrence.role == role);
                let declaration = declarations.next().ok_or_else(missing)?;
                if declarations.next().is_some() {
                    return Err(Diagnostic::at(DiagnosticCode::DuplicateMember, selected).into());
                }
                return Occurrence::from_checked(package, &node.node_id, declaration)
                    .ok_or_else(|| missing().into());
            }
        }
        Err(missing().into())
    }
}

fn relationship_end<'a>(
    original: &'a ModelRelationshipEnd,
    object: &'a EffectiveId,
) -> RelationshipEnd<'a> {
    RelationshipEnd {
        object,
        role: original.role.as_deref(),
        multiplicity: original.multiplicity.map(|bound| RelationshipMultiplicity {
            minimum: bound.lower,
            maximum: bound.upper,
            ordered: bound.ordered,
            unique: bound.unique,
        }),
    }
}

/// The caller's domain package documents and the limits their models are
/// normalized under.
#[derive(Clone, Copy, Debug)]
pub struct ModelDocuments<'a> {
    /// The domain package documents.
    pub packages: &'a ModelPackageInput,
    /// The model normalization limits.
    pub limits: ModelNormalizationLimits,
}

/// The caller's snapshot provision: the snapshot documents, the one selected
/// and the limits its observation is read under.
#[derive(Clone, Copy, Debug)]
pub struct SnapshotProvision<'a> {
    /// The snapshot documents by reference.
    pub snapshots: &'a BTreeMap<DocumentRef, Vec<u8>>,
    /// The selected snapshot.
    pub selected: &'a DocumentRef,
    /// The observation limits.
    pub limits: ObservationLimits,
}

/// One native model prepared by this exact bare-package owner from its
/// authenticated original world. Its model and clock authority are retained
/// intact for all observations within the model's current native run.
#[derive(Debug)]
pub struct PreparedProtocolModel {
    owner: std::sync::Arc<()>,
    instance: std::sync::Arc<()>,
    model: fsl_semantics::model::state::StateModel,
    clock_declarations: ClockDeclarationTable,
    record_catalogue_complete: bool,
}

impl PreparedProtocolModel {
    /// Borrow the original prepared model without admitting or normalizing it.
    #[implements("FR-533-AC-5")]
    pub fn model(&self) -> &fsl_semantics::model::state::StateModel {
        &self.model
    }

    /// Borrow the original table used to prepare this model's native views.
    /// This performs no package read, table reconstruction or reference clone.
    #[implements("FR-226-AC-9", "FR-533-AC-5")]
    pub fn clock_declarations(&self) -> &ClockDeclarationTable {
        &self.clock_declarations
    }

    /// Visit proper by-value record descendants from this model's admitted
    /// transitive conformance table in declaration key order. False means
    /// this model does not own the requested record declaration.
    ///
    /// # Errors
    /// The first caller stop or refused declaration visit.
    #[implements("FSpec-FR-840-AC-5", "FR-359-AC-9")]
    pub fn visit_record_descendants<E: From<Stop>>(
        &self,
        ancestor: &filament_exact::NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut visit: impl FnMut(filament_exact::NodeKey) -> Result<(), E>,
    ) -> Result<bool, E> {
        use filament_semantic_value::declaration::CompositeShape;

        bounds.poll()?;
        if !self.record_catalogue_complete {
            return Ok(false);
        }
        let types = self.model.type_environment();
        let ancestor = match types.composite(ancestor, bounds, storage)? {
            Some(declaration) if matches!(declaration.shape(), CompositeShape::Record(_)) => {
                declaration.key()
            }
            _ => return Ok(false),
        };
        for concrete in types.composites() {
            bounds.poll()?;
            if !matches!(concrete.shape(), CompositeShape::Record(_)) {
                continue;
            }
            let key = concrete.key();
            if key != ancestor && types.composite_conforms(&key, &ancestor, bounds, storage)? {
                visit(key)?;
            }
        }
        Ok(true)
    }
}

impl ReferenceTypeCatalog for PreparedProtocolModel {
    fn conforms(
        &self,
        actual: &EffectiveId,
        expected: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        let Some(declaration) = self
            .model
            .declaration_key_with_work(actual, &mut |_| bounds.poll())?
        else {
            return Ok(false);
        };
        if self.model.is_abstract(declaration) {
            return Ok(false);
        }
        self.model.types.conforms(actual, expected, bounds, storage)
    }

    fn conforms_declared(
        &self,
        actual: &EffectiveId,
        expected: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.model.types.conforms(actual, expected, bounds, storage)
    }

    #[implements("FSpec-FR-840-AC-5")]
    fn visit_concrete_types<'a>(
        &'a self,
        bounds: &Bounds,
        _: &StorageBudget,
        visit: &mut dyn FnMut(&'a EffectiveId) -> Result<(), Stop>,
    ) -> Result<bool, Stop> {
        bounds.poll()?;
        for object in self.model.types.object_types() {
            bounds.poll()?;
            let actual = object.key_ref();
            // Dense type admission supplies the native Clock DATA target as a
            // synthetic declaration. A place identity uses its own scalar
            // route and can never be an instance in an object population.
            if fsl_semantics::model::clock_reference::is_clock_type(actual) {
                continue;
            }
            if let Some(original) = self
                .model
                .declaration_key_with_work(actual, &mut |_| bounds.poll())?
            {
                if !self.model.is_abstract(original) {
                    visit(actual)?;
                }
            } else {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn refused(catalog: CatalogCode, fields: BTreeMap<&'static str, String>) -> AdmissionRecord {
    AdmissionRecord {
        catalog,
        fields,
        path: Vec::new(),
        kernel: None,
    }
}

pub(crate) fn observation_stop<T>(stop: Stop) -> Result<ObservationAdmission<T>, StopRecord> {
    match StopRecord::from_kernel(stop, fsl_foundation::eval_storage::BUILDER_BYTES_SETTING) {
        Ok(stop) => Err(stop),
        Err(_) => Ok(ObservationAdmission::Fault(InternalFault::new(
            "FR-533",
            "non-stop-kernel-failure-at-observation-admission",
        ))),
    }
}

/// The observation result of a failure that admits nothing; the caller's
/// stop stays a stop.
fn not_admitted<T>(failure: AdmissionFailure) -> Result<ObservationAdmission<T>, StopRecord> {
    match failure {
        AdmissionFailure::Refused(record) => Ok(ObservationAdmission::Refused(*record)),
        AdmissionFailure::Incomplete(record) => Ok(ObservationAdmission::Incomplete(*record)),
        AdmissionFailure::Fault(fault) => Ok(ObservationAdmission::Fault(fault)),
        AdmissionFailure::Stopped(stop) => observation_stop(stop),
        AdmissionFailure::Recorded(record) => Err(record),
    }
}

impl<'package> BarePackage<'package> {
    /// Retain the original deposited observation from this exact package
    /// instance for proof lowering and confirmation.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn proof_observation<'a>(
        &self,
        prepared: &'a PreparedProtocolModel,
        observation: &'a AdmittedProtocolObservation<'static>,
    ) -> Option<ProofObservation<'a>>
    where
        'package: 'a,
    {
        (observation.is_for_bare_package(self)
            && observation.is_for_preparation(&prepared.instance))
        .then_some(ProofObservation {
            package: self.package(),
            observation,
            prepared,
        })
    }

    /// Confirm candidate rows under the original prepared model and the
    /// caller's bounds and storage. The candidate becomes a separate
    /// snapshot after the FR-106 current snapshot checks succeed.
    ///
    /// # Errors
    /// The caller's stop; a refused or incomplete candidate is a typed
    /// observation outcome.
    #[implements("FSpec-FR-840-AC-6", "FR-106-AC-72")]
    pub fn admit_proof_snapshot(
        &self,
        original: ProofObservation<'_>,
        candidate: ProofSnapshotCandidate<'_>,
        limits: ObservationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'static>>, StopRecord> {
        if !std::ptr::eq(self.package(), original.package)
            || !original.observation.is_for_bare_package(self)
            || !original
                .observation
                .is_for_preparation(&original.prepared.instance)
        {
            return Ok(ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            )));
        }
        let identity = original.observation.identity();
        let model = original.observation.model_selection();
        let document = match write_environment_candidate(
            identity,
            model,
            candidate.populations,
            candidate.relationships,
            limits.document_bytes,
            bounds,
            storage,
        ) {
            Ok(document) => document,
            Err(failure) => return not_admitted(failure),
        };
        match admit_prepared_snapshot(
            original.prepared.model(),
            &document,
            limits,
            bounds,
            storage,
        ) {
            Ok((environment, usage)) => {
                let populations = environment.population_completeness().clone();
                Ok(ObservationAdmission::Admitted(
                    AdmittedProtocolObservation::admitted_by_bare(
                        self.owner(),
                        model.clone(),
                        identity.clone(),
                        Observation {
                            identity: identity.clone(),
                            populations,
                            environment,
                            out_of_range: Vec::new(),
                        },
                        usage,
                    )
                    .with_snapshot_limits(limits)
                    .owned_by_preparation(&original.prepared.instance),
                ))
            }
            Err(failure) => not_admitted(failure),
        }
    }

    /// Re-admit an exact native proof candidate within the original checked
    /// program and execution scope. Values enter the same object and listed
    /// relationship authorities as document observations.
    ///
    /// # Errors
    /// The original caller's stop. A snapshot with incomplete custody or an
    /// invalid row remains a typed admission outcome.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn admit_native_proof_snapshot(
        &self,
        scope: ProofPopulationScope<'_>,
        program: &Program<'_>,
        candidate: NativeSnapshotCandidate<'_>,
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'static>>, StopRecord> {
        self.admit_native_proof_snapshot_with_references(scope, program, candidate, &[])
    }

    /// Re-admit native rows with explicit population selections for their
    /// typed field references.
    ///
    /// # Errors
    /// The same caller stops and admission outcomes as native replay.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn admit_native_proof_snapshot_with_references(
        &self,
        scope: ProofPopulationScope<'_>,
        program: &Program<'_>,
        candidate: NativeSnapshotCandidate<'_>,
        references: &[NativeFieldReference<'_>],
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'static>>, StopRecord> {
        use fsl_proof_ir::transport::{check_population_snapshot, TransportError};

        let original = scope.observation();
        let (bounds, storage) = scope.execution();
        if !std::ptr::eq(self.package(), original.package)
            || !original.observation.is_for_bare_package(self)
            || !scope.owns_program(program)
        {
            return Ok(ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            )));
        }
        if let Some(maximum) = scope.relationship_rows() {
            let mut count = 0_u128;
            for relationship in candidate.relationships {
                if let Err(stop) = bounds.poll() {
                    return observation_stop(stop);
                }
                count += relationship.instances.len() as u128;
                if count > u128::from(maximum) {
                    return Ok(ObservationAdmission::Refused(refused(
                        CatalogCode::new("stage_limit_exceeded", "values-per-document-exceeded"),
                        BTreeMap::from([("bound", maximum.to_string())]),
                    )));
                }
            }
        }
        let observation = match admit_native_snapshot(
            original.prepared.model(),
            original.observation.observation(),
            candidate,
            references,
            bounds,
            storage,
        ) {
            Ok(observation) => observation,
            Err(failure) => return not_admitted(failure),
        };
        let mut authority = AdmittedProtocolObservation::admitted_by_bare(
            self.owner(),
            original.observation.model_selection().clone(),
            original.observation.identity().clone(),
            observation,
            fsl_semantics::model::observation::AdmissionUsage::default(),
        )
        .owned_by_preparation(&original.prepared.instance);
        if let Some(limits) = original.observation.snapshot_limits() {
            authority = authority.with_snapshot_limits(limits);
        }
        let rows = ProofPopulationSnapshot {
            original,
            candidate: &authority,
        };
        match check_population_snapshot(program, &rows, bounds, storage) {
            Ok(()) => Ok(ObservationAdmission::Admitted(authority)),
            Err(TransportError::Stopped(stop)) => observation_stop(stop),
            Err(TransportError::MissingObservation(_)) => {
                Ok(ObservationAdmission::Incomplete(refused(
                    CatalogCode::new("unavailable_observation", "incomplete-scope"),
                    BTreeMap::from([("what", "candidate-population".to_owned())]),
                )))
            }
            Err(error) => Ok(ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
                BTreeMap::from([("what", format!("{error:?}"))]),
            ))),
        }
    }

    /// Prepare this original member using its same admitted model observation.
    /// The leaf producer checks the original requirement, read census and types.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn prepare_observed_member<'a, Job, Snapshot, Abi>(
        &self,
        original: &'a ObservedProofMember<'a, Job, Job::Declarations>,
    ) -> Result<
        PreparedMember<'a, ObservedProofMember<'a, Job, Job::Declarations>, Snapshot, Abi>,
        ProofRefusal<'a>,
    >
    where
        Job: MemberSource<'a, Snapshot, Abi>,
    {
        if !original.observation().original().is_for_bare_package(self) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original.original()).into());
        }
        prepare_member(original, original.domains.bounds, original.domains.storage)
    }

    /// Retain the selected model's `Call` declaration so snapshot admission
    /// and later Bare calls use the same narrow model type projection.
    ///
    /// Other model declarations are not projected. Packages without exactly
    /// one selected `Call` keep the package-only environment.
    ///
    /// # Errors
    /// The caller's stop while reading or normalizing the selected models.
    #[implements("FR-106-AC-72")]
    pub fn with_call_model(
        mut self,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        self.call_model = self
            .selected_model_call(packages, model_limits, bounds, storage)?
            .map(|(_, declaration)| declaration);
        Ok(self)
    }

    /// The atomic original Clock declaration context read from this package.
    ///
    /// Selection failures retain the existing unsupported representation
    /// boundary; competing authenticated origins retain both declarations.
    /// The caller's stop is [`AdmissionFailure::Stopped`].
    pub fn clock_declaration_table(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        AdmissionFailure,
    > {
        use fsl_semantics::model::clock_reference::normalization::ClockDeclarationResolutionError;
        let unsupported = || {
            AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([("reason", "missing-type-representation".to_owned())]),
            )))
        };
        let declarations =
            self.clock_declarations(bounds, storage)
                .map_err(|failure| match failure.stop() {
                    Some(stop) => AdmissionFailure::Stopped(stop.clone()),
                    None => unsupported(),
                })?;
        let models = crate::TimedModelNodes::from_admitted(self.package(), bounds, storage)
            .map_err(|failure| match failure {
                crate::TimedModelReadFailure::Stopped(stop) => AdmissionFailure::Stopped(stop),
                crate::TimedModelReadFailure::Preparation(failure) => match failure.stop() {
                    Some(stop) => AdmissionFailure::Stopped(stop.clone()),
                    None => unsupported(),
                },
                crate::TimedModelReadFailure::Shape(_) => unsupported(),
            })?;
        declarations
            .table(&models, bounds, storage)
            .map_err(|failure| {
                let (catalog, first, second) = match failure {
                    crate::ClockDeclarationTableError::Resolution(
                        ClockDeclarationResolutionError::Fault(fault),
                    ) => {
                        return AdmissionFailure::Fault(fault);
                    }
                    crate::ClockDeclarationTableError::Resolution(
                        ClockDeclarationResolutionError::Stopped(stop),
                    ) => {
                        return AdmissionFailure::Stopped(stop);
                    }
                    crate::ClockDeclarationTableError::Resolution(
                        ClockDeclarationResolutionError::Ambiguous(origins),
                    ) => (
                        CatalogCode::new("ambiguous_declaration", "ambiguous-name"),
                        format!("{:?}", origins.first),
                        format!("{:?}", origins.second),
                    ),
                    crate::ClockDeclarationTableError::Collision(origins) => (
                        CatalogCode::new("conflicting_declaration", "duplicate-declaration"),
                        format!("{:?}", origins.first),
                        format!("{:?}", origins.second),
                    ),
                };
                AdmissionFailure::Refused(Box::new(refused(
                    catalog,
                    BTreeMap::from([("first", first), ("second", second)]),
                )))
            })
    }
    /// Prepare the native model once, before execution, using the original
    /// authenticated world retained by the package's model input. In particular,
    /// this preserves any dense-model data already restored to that world.
    ///
    /// `selected` is the model input's actual selection, including its source
    /// definitions and clock places. Clock declaration authority is always read
    /// from this package rather than accepted from the supplied selection.
    ///
    /// # Errors
    /// Returns the native model admission failure, or refuses a world or model
    /// selection belonging to another package owner.
    #[implements("FR-533-AC-5", "FR-533-AC-6", "FR-106-AC-72", "FR-226-AC-9")]
    pub fn prepare_protocol_model(
        &self,
        original_world: &crate::BareWorld,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        self.prepare_protocol_model_using(
            original_world,
            selected,
            (bounds, storage),
            |selected, table| {
                fsl_semantics::model::state::StateModel::new(
                    selected.with_clock_declaration_table(table),
                    original_world.types().checked_copy(bounds, storage)?,
                    packages,
                    model_limits,
                    bounds,
                    storage,
                )
            },
        )
    }

    /// Prepare this exact world's model over the original already-normalized
    /// owners, preserving their native limits, counters and shared fields.
    ///
    /// # Errors
    /// The same owner/selection refusals as the ordinary sibling and the
    /// original retained-model selection or normalization failure.
    pub fn prepare_protocol_model_with_normalized_models(
        &self,
        original_world: &crate::BareWorld,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        owners: &std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        self.prepare_protocol_model_using(
            original_world,
            selected,
            (bounds, storage),
            |selected, table| {
                fsl_semantics::model::state::StateModel::from_prepared_models(
                    selected.with_clock_declaration_table(table),
                    original_world.types().checked_copy(bounds, storage)?,
                    owners,
                )
            },
        )
    }

    /// Prepare over this exact immutable world and the original normalized
    /// model owners. Both broader owners keep their actual fields in place.
    ///
    /// # Errors
    /// The original owner/selection and normalized-model admission failures.
    #[implements("FR-226-AC-13", "FR-533-AC-6", "FR-940-AC-61")]
    pub fn prepare_protocol_model_with_retained_normalized_models(
        &self,
        original_world: &std::sync::Arc<crate::BareWorld>,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        owners: &std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        use fsl_semantics::model::state::StateModel;
        self.prepare_protocol_model_using(
            original_world,
            selected,
            (bounds, storage),
            |selected, table| {
                StateModel::from_prepared_models_with_type_environment_owner(
                    selected.with_clock_declaration_table(table),
                    original_world.clone(),
                    owners,
                )
            },
        )
    }

    #[implements("FR-226-AC-13", "FR-533-AC-6", "FR-940-AC-61")]
    fn prepare_protocol_model_using(
        &self,
        original_world: &crate::BareWorld,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        (bounds, storage): (&Bounds, &StorageBudget),
        build: impl FnOnce(
            fsl_semantics::model::observation::ModelSelections<'_>,
            &ClockDeclarationTable,
        ) -> Result<fsl_semantics::model::state::StateModel, AdmissionFailure>,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        if !original_world.belongs_to(self) {
            return Err(AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ))));
        }
        self.witness().map_err(|failure| {
            let reason = match failure {
                crate::BareSelectionFailure::Identity(refusal) => {
                    crate::reader_protocol_projection::UnsupportedReason::from(refusal).name()
                }
                other => match other.stop() {
                    Some(stop) => return AdmissionFailure::Stopped(stop.clone()),
                    None => "missing-type-representation".to_owned(),
                },
            };
            AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason),
                ]),
            )))
        })?;
        let admitted = self.model_selections();
        let sources = self.source_units().map_err(|failure| match failure {
            crate::source_model_read::SourceModelFault::Stopped(stop) => {
                AdmissionFailure::Stopped(stop)
            }
            _ => AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "FR-533",
                "prepared-world-retains-authenticated-source-unit-identities",
            )),
        })?;
        if selected.selections().iter().any(|model| {
            !admitted.contains(model)
                && !sources
                    .iter()
                    .any(|source| source.identity == model.identity)
        }) {
            return Err(AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ))));
        }
        let table = self.clock_declaration_table(bounds, storage)?;
        let model = super::state_model::with_population_domains(build(selected, &table)?);
        Ok(PreparedProtocolModel {
            owner: self.owner(),
            instance: std::sync::Arc::new(()),
            model,
            clock_declarations: table,
            record_catalogue_complete: self.objects.is_ok(),
        })
    }

    /// Observe the same native model through its original bare-package owner.
    /// The model, types, normalization owners and clock authority are reused;
    /// no model admission, native identity join or fresh allowance occurs here.
    ///
    /// # Preconditions
    /// `state` was produced or admitted within this prepared model's current
    /// run. As with `StateModel::protocol_observation`, raw transport values and
    /// handcrafted Clock references must instead use document admission.
    ///
    /// # Errors
    /// The caller's stop; it is never an admission outcome.
    #[implements("FR-533-AC-5", "FR-533-AC-6", "FR-226-AC-9")]
    pub fn admit_prepared_protocol_state(
        &self,
        prepared: &PreparedProtocolModel,
        model: &DomainPackageRef,
        state: &fsl_semantics::model::state::ModelState,
        identity: DocumentRef,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'static>>, StopRecord> {
        if !std::sync::Arc::ptr_eq(&prepared.owner, &self.owner())
            || !prepared.model.selects_model(model)
        {
            return Ok(ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            )));
        }
        match prepared
            .model
            .protocol_observation(state, identity.clone(), bounds, storage)
        {
            Ok(observation) => Ok(ObservationAdmission::Admitted(
                AdmittedProtocolObservation::admitted_by_bare(
                    self.owner(),
                    model.clone(),
                    identity,
                    observation,
                    fsl_semantics::model::observation::AdmissionUsage::default(),
                )
                .owned_by_preparation(&prepared.instance),
            )),
            Err(failure) => not_admitted(failure),
        }
    }

    /// Admit a simulated current state against this package's selected models
    /// and type environment. The resulting authority belongs to this exact
    /// bare package, as an admitted snapshot's authority does.
    ///
    /// # Errors
    /// The caller's stop; it is never an admission outcome.
    pub fn admit_protocol_state(
        &self,
        model: &DomainPackageRef,
        documents: ModelDocuments<'_>,
        state: &fsl_semantics::model::state::ModelState,
        identity: DocumentRef,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'static>>, StopRecord> {
        if !self.model_selections().contains(model) {
            return Ok(ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            )));
        }
        let unsupported = |reason: &str| {
            ObservationAdmission::Refused(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason.to_owned()),
                ]),
            ))
        };
        if let Err(failure) = self.witness() {
            return match failure {
                crate::BareSelectionFailure::Identity(refusal) => Ok(unsupported(
                    &crate::reader_protocol_projection::UnsupportedReason::from(refusal).name(),
                )),
                other => match other.stop() {
                    Some(stop) => observation_stop(stop.clone()),
                    None => Ok(unsupported("missing-type-representation")),
                },
            };
        }
        if self.object_declarations().is_err() {
            return Ok(unsupported("missing-type-representation"));
        }
        let world = match self.world(bounds, storage) {
            Ok(world) => world,
            Err(failure) => {
                return match failure.stop() {
                    Some(stop) => observation_stop(stop.clone()),
                    None => Ok(unsupported("missing-type-representation")),
                };
            }
        };
        let table = match self.clock_declaration_table(bounds, storage) {
            Ok(table) => table,
            Err(failure) => return not_admitted(failure),
        };
        let selections = self.model_selections();
        let observed = world
            .types()
            .checked_copy(bounds, storage)
            .map_err(AdmissionFailure::from)
            .and_then(|types| {
                fsl_semantics::model::state::StateModel::new(
                    fsl_semantics::model::observation::ModelSelections::new(
                        selections.as_slice(),
                        &[],
                    )
                    .with_clock_declaration_table(&table),
                    types,
                    documents.packages,
                    documents.limits,
                    bounds,
                    storage,
                )
            })
            .and_then(|model| model.protocol_observation(state, identity.clone(), bounds, storage));
        match observed {
            Ok(observation) => Ok(ObservationAdmission::Admitted(
                AdmittedProtocolObservation::admitted_by_bare(
                    self.owner(),
                    model.clone(),
                    identity,
                    observation,
                    fsl_semantics::model::observation::AdmissionUsage::default(),
                ),
            )),
            Err(failure) => not_admitted(failure),
        }
    }

    /// Admit the current snapshot a package function call resolves its
    /// Reference and Population arguments against (FR-650). The model
    /// selections, checked types and witness rows come from this admitted
    /// V2 package and its supplied package rows.
    pub fn admit_call_snapshot(
        &self,
        documents: ModelDocuments<'_>,
        provision: SnapshotProvision<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        (
            fsl_semantics::model::object_environment::ObjectEnvironment,
            fsl_semantics::model::observation::AdmissionUsage,
        ),
        AdmissionFailure,
    > {
        let (world, model_selections) =
            self.call_snapshot_world(documents.packages, documents.limits, bounds, storage)?;
        let model_selections = model_selections
            .map(|selection| vec![selection])
            .unwrap_or_else(|| self.model_selections());
        let table = self.clock_declaration_table(bounds, storage)?;
        fsl_semantics::model::observation::admit_current_snapshot(
            fsl_semantics::model::observation::ModelSelections::new(
                model_selections.as_slice(),
                &[],
            )
            .with_clock_declaration_table(&table),
            world.types(),
            documents.packages,
            documents.limits,
            provision.snapshots,
            provision.selected,
            provision.limits,
            bounds,
            storage,
        )
    }

    /// [`Self::admit_call_snapshot`] retaining the effective model views
    /// from the same snapshot admission for subsequent population binding.
    /// The returned views are moved from admission without normalization.
    pub fn admit_call_snapshot_with_views(
        &self,
        documents: ModelDocuments<'_>,
        provision: SnapshotProvision<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        (
            fsl_semantics::model::object_environment::ObjectEnvironment,
            fsl_semantics::model::observation::AdmissionUsage,
            Vec<fsl_semantics::model::normalize::EffectiveView>,
        ),
        AdmissionFailure,
    > {
        let (world, model_selections) =
            self.call_snapshot_world(documents.packages, documents.limits, bounds, storage)?;
        let model_selections = model_selections
            .map(|selection| vec![selection])
            .unwrap_or_else(|| self.model_selections());
        let table = self.clock_declaration_table(bounds, storage)?;
        fsl_semantics::model::observation::admit_current_snapshot_with_views(
            fsl_semantics::model::observation::ModelSelections::new(
                model_selections.as_slice(),
                &[],
            )
            .with_clock_declaration_table(&table),
            world.types(),
            documents.packages,
            documents.limits,
            provision.snapshots,
            provision.selected,
            provision.limits,
            bounds,
            storage,
        )
    }

    /// Admit the snapshot and retain the genuine per-model normalization
    /// owners for population binding and reference identity work. Each owner
    /// keeps the exact identities and original meter used by this admission.
    pub fn admit_call_snapshot_with_provenance(
        &self,
        documents: ModelDocuments<'_>,
        provision: SnapshotProvision<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        (
            fsl_semantics::model::object_environment::ObjectEnvironment,
            fsl_semantics::model::observation::AdmissionUsage,
            Vec<fsl_semantics::model::intake::NormalizedModel>,
        ),
        AdmissionFailure,
    > {
        let (world, model_selections) =
            self.call_snapshot_world(documents.packages, documents.limits, bounds, storage)?;
        let model_selections = model_selections
            .map(|selection| vec![selection])
            .unwrap_or_else(|| self.model_selections());
        fsl_semantics::model::observation::admit_current_snapshot_with_provenance(
            model_selections.as_slice(),
            world.types(),
            documents.packages,
            documents.limits,
            provision.snapshots,
            provision.selected,
            provision.limits,
            bounds,
            storage,
        )
    }

    #[implements("FR-106-AC-72")]
    fn call_snapshot_world(
        &self,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(crate::BareWorld, Option<DomainPackageRef>), AdmissionFailure> {
        let unsupported = |reason: &str| {
            AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason.to_owned()),
                ]),
            )))
        };
        let unrepresented = |failure: crate::BareSelectionFailure| match failure.stop() {
            Some(stop) => AdmissionFailure::Stopped(stop.clone()),
            None => unsupported("missing-type-representation"),
        };
        if let Err(failure) = self.witness() {
            return Err(match failure {
                crate::BareSelectionFailure::Identity(refusal) => unsupported(
                    &crate::reader_protocol_projection::UnsupportedReason::from(refusal).name(),
                ),
                other => unrepresented(other),
            });
        }
        let mut world = self.world(bounds, storage).map_err(unrepresented)?;
        let selected_call = self.selected_model_call(packages, limits, bounds, storage)?;
        let model_selection = selected_call
            .as_ref()
            .map(|(selection, _)| selection.clone());
        if let Some((_, call)) = selected_call {
            let call_is_unrepresented = !world
                .types()
                .object_types()
                .any(|declaration| declaration == &call);
            if call_is_unrepresented {
                world = world
                    .with_model_object(call, bounds, storage)
                    .map_err(unrepresented)?;
            }
        } else if self.object_declarations().is_err() {
            return Err(unsupported("missing-type-representation"));
        }
        Ok((world, model_selection))
    }

    /// Reconstruct only the model-owned `Call` in this package's selected
    /// model inputs. Other model declarations remain outside this
    /// raw-v2 snapshot projection.
    ///
    /// # Errors
    /// The caller's stop while reading, normalizing or copying the models.
    #[implements("FR-106-AC-72")]
    fn selected_model_call(
        &self,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(DomainPackageRef, ObjectTypeDeclaration)>, Stop> {
        use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};
        let selections = self.model_selections();
        let offered: Vec<_> = selections
            .iter()
            .map(|selection| selection.identity.clone())
            .collect();
        let Ok(admitted) =
            fsl_semantics::model::intake::admit_selections(&offered, packages, limits.intake)
        else {
            return Ok(None);
        };
        let mut found = None;
        for (selection, document) in admitted {
            let Ok(domain) = fsl_semantics::model::intake::read_domain_package(
                selection, &document, bounds, storage,
            )?
            else {
                return Ok(None);
            };
            let Some(call) = domain.records.iter().find_map(|record| match record {
                DomainPackageRecord::ObjectType(object)
                    if object.key.package == domain.model_selection.identity
                        && object.key.node.rsplit('/').next() == Some("Call") =>
                {
                    Some(object)
                }
                _ => None,
            }) else {
                continue;
            };
            if found.is_some() {
                return Ok(None);
            }
            let view = match normalize(&domain, limits, bounds, storage) {
                NormalizeOutcome::Completed(view) => view,
                NormalizeOutcome::Stopped(stop) => return Err(stop),
                NormalizeOutcome::Refused(_) | NormalizeOutcome::Incomplete(_) => {
                    return Ok(None);
                }
            };
            let Some(effective_id) = view.type_identities().get(&call.key) else {
                return Ok(None);
            };
            let Some(declaration) =
                call_object_declaration(&domain, effective_id.clone(), bounds, storage)?
            else {
                return Ok(None);
            };
            found = Some((domain.model_selection.clone(), declaration));
        }
        Ok(found)
    }

    /// Admit one current snapshot for a model this package selects, over the
    /// package's own reads, its supply and the caller's domain package
    /// documents (FR-533 "Observation admission"). The returned authority
    /// belongs to this `BarePackage` value alone.
    ///
    /// # Errors
    /// The caller's stop; it is never an admission outcome.
    #[implements("FR-106-AC-72")]
    pub fn admit_protocol_observation(
        &self,
        model: &DomainPackageRef,
        documents: ModelDocuments<'_>,
        provision: SnapshotProvision<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObservationAdmission<AdmittedProtocolObservation<'static>>, StopRecord> {
        if !self.model_selections().contains(model) {
            return Ok(ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            )));
        }
        let unsupported = |reason: &str| {
            ObservationAdmission::Refused(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason.to_owned()),
                ]),
            ))
        };
        let unrepresented = |failure: crate::BareSelectionFailure| match failure.stop() {
            Some(stop) => observation_stop(stop.clone()),
            None => Ok(unsupported("missing-type-representation")),
        };
        if let Err(failure) = self.witness() {
            return match failure {
                crate::BareSelectionFailure::Identity(refusal) => Ok(unsupported(
                    &crate::reader_protocol_projection::UnsupportedReason::from(refusal).name(),
                )),
                other => unrepresented(other),
            };
        }
        let world = if self.call_model.is_some() {
            match self.call_snapshot_world(documents.packages, documents.limits, bounds, storage) {
                Ok((world, Some(selected))) if &selected == model => world,
                Ok(_) => {
                    return Ok(ObservationAdmission::Refused(refused(
                        CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                        BTreeMap::new(),
                    )));
                }
                Err(failure) => return not_admitted(failure),
            }
        } else {
            match self.world(bounds, storage) {
                Ok(world) => world,
                Err(failure) => return unrepresented(failure),
            }
        };
        if self.call_model.is_none() && self.object_declarations().is_err() {
            return Ok(unsupported("missing-type-representation"));
        }
        let table = match self.clock_declaration_table(bounds, storage) {
            Ok(table) => table,
            Err(failure) => return not_admitted(failure),
        };
        match admit_current_snapshot(
            fsl_semantics::model::observation::ModelSelections::new(
                core::slice::from_ref(model),
                &[],
            )
            .with_clock_declaration_table(&table),
            world.types(),
            documents.packages,
            documents.limits,
            provision.snapshots,
            provision.selected,
            provision.limits,
            bounds,
            storage,
        ) {
            Ok((environment, usage)) => {
                let populations = environment.population_completeness().clone();
                Ok(ObservationAdmission::Admitted(
                    AdmittedProtocolObservation::admitted_by_bare(
                        self.owner(),
                        model.clone(),
                        provision.selected.clone(),
                        Observation {
                            identity: provision.selected.clone(),
                            populations,
                            environment,
                            out_of_range: Vec::new(),
                        },
                        usage,
                    )
                    .with_snapshot_limits(provision.limits),
                ))
            }
            Err(failure) => not_admitted(failure),
        }
    }
}

#[implements("FR-106-AC-72")]
fn call_object_declaration(
    domain: &DomainPackage,
    effective_id: filament_exact::EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ObjectTypeDeclaration>, Stop> {
    let Some(call) = domain.records.iter().find_map(|record| match record {
        DomainPackageRecord::ObjectType(object)
            if object.key.package == domain.model_selection.identity
                && object.key.node.rsplit('/').next() == Some("Call") =>
        {
            Some(object)
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    if !call.supertypes.is_empty() {
        return Ok(None);
    }
    let mut fields = Vec::new();
    for record in &domain.records {
        let DomainPackageRecord::FieldMember(field) = record else {
            continue;
        };
        // A raw Clock field is a declared place, not an ordinary snapshot
        // member. Snapshot data can carry a ClockReference through a
        // reference-valued model field, but place fields such as Call.x/y
        // and collections such as Call.q are described by the clock
        // declaration table instead.
        if field.owner != call.key || matches!(&field.value_type, ValueTypeRef::Clock) {
            continue;
        }
        let Some(name) = field.key.node.rsplit('/').next() else {
            continue;
        };
        let Some(value_type) = model_field_type(
            domain,
            &field.value_type,
            field.multiplicity,
            bounds,
            storage,
        )?
        else {
            continue;
        };
        fields.push(FieldDeclaration::new(name, value_type, field.presence));
    }
    if fields.is_empty() {
        return Ok(None);
    }
    fields.sort_by(|left, right| left.name().cmp(right.name()));
    Ok(Some(ObjectTypeDeclaration::new(
        effective_id,
        "Call",
        fields,
    )))
}

fn native_value_type(
    native: fsl_semantics::model::domain_package::NativeValueType,
) -> Option<ValueType> {
    use fsl_semantics::model::domain_package::NativeValueType;
    Some(match native {
        NativeValueType::Boolean => ValueType::Boolean,
        NativeValueType::Integer => ValueType::Integer,
        NativeValueType::Uuid => ValueType::Uuid,
        NativeValueType::Timestamp => ValueType::Timestamp,
        NativeValueType::String => ValueType::String,
        NativeValueType::Bytes => ValueType::Bytes,
        NativeValueType::JsonObject => ValueType::JsonObject,
        _ => return None,
    })
}

/// The value type `value_type` names with its alias chain followed, without
/// recursion, so a chain of any length uses constant native stack. A chain
/// longer than the package has records revisits a record, which is a cycle
/// and resolves to nothing, as any other unresolved reference does. Values
/// the domain package retains are copied under the caller's bounds.
fn alias_free_type(
    domain: &DomainPackage,
    value_type: &ValueTypeRef,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ValueType>, Stop> {
    use fsl_semantics::model::domain_package::ScalarValueDomain;
    let mut current = value_type;
    for _ in 0..=domain.records.len() {
        match current {
            ValueTypeRef::Clock => {
                return Ok(Some(fsl_semantics::model::clock_reference::reference_type()))
            }
            ValueTypeRef::Resolved(resolved) => {
                return resolved.checked_copy(bounds, storage).map(Some)
            }
            ValueTypeRef::Native(native) => return Ok(native_value_type(*native)),
            ValueTypeRef::Package(key) => {
                let Some(record) = domain.records.iter().find(|record| record.key() == key) else {
                    return Ok(None);
                };
                match record {
                    DomainPackageRecord::AliasType(alias) => current = &alias.target,
                    DomainPackageRecord::ScalarType(scalar) => {
                        return match &scalar.domain {
                            // An empty interval names no type.
                            ScalarValueDomain::Integer { lower, upper } if lower > upper => {
                                Ok(None)
                            }
                            ScalarValueDomain::Integer { lower, upper } => {
                                IntegerInterval::construct(
                                    Integer::from(*lower),
                                    Integer::from(*upper),
                                    bounds,
                                    storage,
                                )
                                .map(|interval| Some(ValueType::Int(interval)))
                            }
                            ScalarValueDomain::Text(value) => Ok(Some(ValueType::Text(*value))),
                            ScalarValueDomain::Decimal(value) => value
                                .checked_copy(bounds, storage)
                                .map(|decimal| Some(ValueType::Decimal(decimal))),
                            ScalarValueDomain::Native(native) => Ok(native_value_type(*native)),
                            _ => Ok(None),
                        };
                    }
                    _ => return Ok(None),
                }
            }
            ValueTypeRef::Unit(_) => return Ok(None),
        }
    }
    Ok(None)
}

#[implements("FR-106-AC-72")]
fn model_field_type(
    domain: &DomainPackage,
    value_type: &ValueTypeRef,
    multiplicity: Multiplicity,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ValueType>, Stop> {
    let Some(value_type) = alias_free_type(domain, value_type, bounds, storage)? else {
        return Ok(None);
    };
    if multiplicity.lower == 1 && multiplicity.upper == Some(1) {
        return Ok(Some(value_type));
    }
    let kind = match (multiplicity.ordered, multiplicity.unique) {
        (true, true) => CollectionKind::OrderedSet,
        (true, false) => CollectionKind::Sequence,
        (false, true) => CollectionKind::Set,
        (false, false) => CollectionKind::Bag,
    };
    let bound = match multiplicity.upper {
        Some(upper) => match CardinalityBound::new(multiplicity.lower, upper) {
            Ok(bound) => Some(bound),
            Err(_) => return Ok(None),
        },
        None if multiplicity.lower == 0 => None,
        None => return Ok(None),
    };
    ValueType::collection(
        CollectionType::new(kind, value_type, bound),
        bounds,
        storage,
    )
    .map(Some)
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::term_scan::deep::{limits, on_small_stack};
    use filament_checked::key::DeclarationKey;
    use fsl_semantics::model::domain_package::{
        AliasTypeRecord, NativeValueType, ScalarTypeRecord, ScalarValueDomain,
    };
    use ix_trace_rs::trace;

    fn key(index: usize) -> DeclarationKey {
        DeclarationKey::fixture(format!("T{index}"))
    }

    fn package(records: Vec<DomainPackageRecord>) -> DomainPackage {
        DomainPackage::new(
            DomainPackageRef {
                identity: "test/orders".to_owned(),
            },
            records,
        )
    }

    /// `length` aliases `T0 -> T1 -> ..`, the last naming `end`.
    fn alias_chain(length: usize, end: ValueTypeRef) -> DomainPackage {
        package(
            (0..length)
                .map(|index| {
                    DomainPackageRecord::AliasType(AliasTypeRecord {
                        key: key(index),
                        target: if index + 1 == length {
                            end.clone()
                        } else {
                            ValueTypeRef::Package(key(index + 1))
                        },
                    })
                })
                .collect(),
        )
    }

    const ONE: Multiplicity = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };

    /// The recursive form this module replaced, for ordinary inputs.
    fn recursive_reference(
        domain: &DomainPackage,
        value_type: &ValueTypeRef,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Option<ValueType> {
        let value_type = match value_type {
            ValueTypeRef::Clock => fsl_semantics::model::clock_reference::reference_type(),
            ValueTypeRef::Resolved(value_type) => value_type.checked_copy(bounds, storage).ok()?,
            ValueTypeRef::Native(native) => native_value_type(*native)?,
            ValueTypeRef::Package(key) => {
                let record = domain.records.iter().find(|record| record.key() == key)?;
                match record {
                    DomainPackageRecord::AliasType(alias) => {
                        return recursive_reference(domain, &alias.target, bounds, storage);
                    }
                    DomainPackageRecord::ScalarType(scalar) => match &scalar.domain {
                        ScalarValueDomain::Integer { lower, upper } => ValueType::Int(
                            IntegerInterval::construct(
                                Integer::from(*lower),
                                Integer::from(*upper),
                                bounds,
                                storage,
                            )
                            .ok()?,
                        ),
                        ScalarValueDomain::Native(native) => {
                            return recursive_reference(
                                domain,
                                &ValueTypeRef::Native(*native),
                                bounds,
                                storage,
                            );
                        }
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            ValueTypeRef::Unit(_) => return None,
        };
        Some(value_type)
    }

    /// The loop agrees with the recursive form on each kind of alias end.
    #[test]
    fn alias_free_type_matches_the_recursive_form() {
        let (bounds, storage) = limits();
        let scalar_integer = DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key: key(10),
            domain: ScalarValueDomain::Integer { lower: 0, upper: 9 },
        });
        let scalar_native = DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key: key(11),
            domain: ScalarValueDomain::Native(NativeValueType::Uuid),
        });
        let mut records = alias_chain(3, ValueTypeRef::Package(key(10))).records;
        records.push(scalar_integer);
        records.push(scalar_native);
        let domain = package(records);
        for start in [
            ValueTypeRef::Package(key(0)),
            ValueTypeRef::Package(key(10)),
            ValueTypeRef::Package(key(11)),
            ValueTypeRef::Package(key(99)),
            ValueTypeRef::Clock,
            ValueTypeRef::Native(NativeValueType::Bytes),
            ValueTypeRef::Unit("u".to_owned()),
        ] {
            assert_eq!(
                model_field_type(&domain, &start, ONE, &bounds, &storage).unwrap(),
                recursive_reference(&domain, &start, &bounds, &storage),
                "{start:?}"
            );
        }
    }

    /// FR-106-AC-72: a 10,000-link alias chain resolves on a 512 KiB stack,
    /// where the recursive form needed one frame per link.
    #[trace("FR-106-AC-72")]
    #[test]
    fn model_field_type_follows_a_deep_alias_chain_on_a_small_stack() {
        on_small_stack(|| {
            let (bounds, storage) = limits();
            let domain = alias_chain(10_000, ValueTypeRef::Native(NativeValueType::Integer));
            assert_eq!(
                model_field_type(
                    &domain,
                    &ValueTypeRef::Package(key(0)),
                    ONE,
                    &bounds,
                    &storage
                ),
                Ok(Some(ValueType::Integer))
            );
        });
    }

    /// An alias cycle names no type, where the recursive form never returned.
    #[test]
    fn an_alias_cycle_resolves_to_nothing() {
        let (bounds, storage) = limits();
        let mut records = alias_chain(3, ValueTypeRef::Package(key(0))).records;
        records.truncate(3);
        let domain = package(records);
        assert_eq!(
            model_field_type(
                &domain,
                &ValueTypeRef::Package(key(0)),
                ONE,
                &bounds,
                &storage
            ),
            Ok(None)
        );
    }
}
