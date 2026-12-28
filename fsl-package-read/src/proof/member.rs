// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-owned inputs to the shared checked proof-member producer.

use filament_contract_model::{CheckedNodeId, SelectedExactIdentities};
use filament_exact::{Bounds as ExecutionBounds, Stop, StorageBudget, ValueType};
use fsl_foundation::eval_storage::LeasedVec;
use fsl_foundation::exec::StorageOwner;
use fsl_proof_ir::{
    rule::RuleKind,
    shape::{AdmittedUnitWorld, Declarations, DomainSite, Nominal, ReferenceDomain},
    term::{
        original_reads, Bounds as ProofBounds, CallResult, Diagnostic, DiagnosticCode, Invocation,
        MemberOrigin, MemberSource, ProofRefusal, ReadSite,
    },
};
use ix_trace_rs::implements;

use super::{ProofJob, ProofSource, ProofTarget};
use crate::BarePackage;

/// One no-call scalar rule with its original checked reads and type owner.
///
/// This adapter borrows the same package reader that retains the joined
/// identities and exact type projections. The shared producer validates each
/// domain again against that same package before preparing the program.
pub struct CheckedProofMember<'a, Snapshot = (), Abi = ()> {
    original: super::Occurrence<'a>,
    source: MemberOrigin<'a>,
    kind: RuleKind,
    declarations: CheckedDeclarations<'a>,
    reads: LeasedVec<ReadSite<'a>>,
    invocation: Invocation<'a, Snapshot, Abi>,
    proof_bounds: &'a ProofBounds,
    execution_bounds: &'a ExecutionBounds,
    storage: &'a StorageBudget,
}

impl<'a, Snapshot, Abi> CheckedProofMember<'a, Snapshot, Abi> {
    /// Project one selected rule from its original checked reader and the
    /// provider's existing invocation, when the rule requires a call.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn rule(
        job: &'a ProofJob<'a>,
        target: &ProofTarget<'a>,
        reader: &'a BarePackage<'a>,
        proof_bounds: &'a ProofBounds,
        invocation: Invocation<'a, Snapshot, Abi>,
        quantity_scope: Option<&'a AdmittedUnitWorld<'a>>,
        bounds: &'a ExecutionBounds,
        storage: &'a StorageBudget,
    ) -> Result<Self, ProofRefusal<'a>> {
        let original = job.original();
        let refuse = || Diagnostic::at(DiagnosticCode::MissingMember, original).into();
        if !core::ptr::eq(reader.package(), original.package()) || reader.identities().is_none() {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }
        if quantity_scope.is_some_and(|world| !world.belongs_to(original.package())) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }

        let ProofTarget::Rule { subject, kind, .. } = target else {
            return Err(refuse());
        };
        let selected = subject.occurrence();
        if !core::ptr::eq(selected.package(), original.package())
            || !core::ptr::eq(selected.original(), original.original())
            || !core::ptr::eq(selected.site(), original.site())
        {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }

        let source = match job.source() {
            ProofSource::Requirement(row) => MemberOrigin::Requirement(row),
            ProofSource::Function(_) => MemberOrigin::Function(original),
        };
        let census = original_reads(source, *kind, original, &invocation, bounds, storage)?;
        let identities = reader
            .identities()
            .ok_or_else(|| Diagnostic::at(DiagnosticCode::ForeignOwner, original))?;
        let declarations = CheckedDeclarations {
            reader,
            identities,
            quantity_scope,
        };
        let owner = StorageOwner::new(storage.clone(), "storage.builder_bytes");
        let mut reads = LeasedVec::new(&owner).map_err(ProofRefusal::Stopped)?;
        for binding in census.bindings() {
            let domain = declarations
                .exact_type(binding.target())
                .map_err(ProofRefusal::Stopped)?
                .ok_or_else(refuse)?;
            if !scalar_domain(domain) {
                return Err(refuse());
            }
            reads
                .push(binding.project(domain).map_err(ProofRefusal::from)?)
                .map_err(ProofRefusal::Stopped)?;
        }
        let condition = census.condition();
        let condition_domain = declarations
            .exact_type(condition.type_subject())
            .map_err(ProofRefusal::Stopped)?
            .ok_or_else(refuse)?;
        if !scalar_domain(condition_domain) {
            return Err(refuse());
        }
        reads
            .push(ReadSite::project(
                original,
                condition.phase(),
                0,
                condition.path(),
                condition_domain,
            ))
            .map_err(ProofRefusal::Stopped)?;

        Ok(Self {
            original,
            source,
            kind: *kind,
            declarations,
            reads,
            invocation,
            proof_bounds,
            execution_bounds: bounds,
            storage,
        })
    }
}

impl<'a> CheckedProofMember<'a, (), ()> {
    /// Project the selected no-call rule from its original checked reader.
    ///
    /// This first slice admits scalar/Boolean domains only. Composite,
    /// collection, reference and population rules remain refused until the
    /// reader can lend the corresponding original declarations.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn no_call_rule(
        job: &'a ProofJob<'a>,
        target: &ProofTarget<'a>,
        reader: &'a BarePackage<'a>,
        proof_bounds: &'a ProofBounds,
        bounds: &'a ExecutionBounds,
        storage: &'a StorageBudget,
    ) -> Result<Self, ProofRefusal<'a>> {
        Self::rule(
            job,
            target,
            reader,
            proof_bounds,
            Invocation::InputsOnly,
            None,
            bounds,
            storage,
        )
    }
}

impl<'a, Snapshot, Abi> MemberSource<'a, Snapshot, Abi> for CheckedProofMember<'a, Snapshot, Abi> {
    type Declarations = CheckedDeclarations<'a>;

    fn original(&self) -> super::Occurrence<'a> {
        self.original
    }

    fn selection(&self) -> Option<MemberOrigin<'a>> {
        Some(self.source)
    }

    fn declarations(&self) -> &Self::Declarations {
        &self.declarations
    }

    fn execution_scope(&self) -> Option<(&'a ExecutionBounds, &'a StorageBudget)> {
        Some((self.execution_bounds, self.storage))
    }

    fn kind(&self) -> RuleKind {
        self.kind
    }

    fn bounds(&self) -> &ProofBounds {
        &self.proof_bounds
    }

    fn reads(&self) -> &[ReadSite<'a>] {
        self.reads.as_slice()
    }

    fn invocation(&self) -> &Invocation<'a, Snapshot, Abi> {
        &self.invocation
    }

    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    fn call_result_domain(&self, result: CallResult<'a>) -> Option<&'a ValueType> {
        if !core::ptr::eq(
            result.original().package(),
            self.declarations.reader.package(),
        ) {
            return None;
        }
        self.declarations
            .exact_type(result.type_subject())
            .ok()
            .flatten()
    }
}

/// Checked type/declaration loans from the same immutable package reader.
pub struct CheckedDeclarations<'a> {
    reader: &'a BarePackage<'a>,
    identities: &'a SelectedExactIdentities,
    quantity_scope: Option<&'a AdmittedUnitWorld<'a>>,
}

impl<'a> CheckedDeclarations<'a> {
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    fn exact_type(&self, subject: &CheckedNodeId) -> Result<Option<&'a ValueType>, Stop> {
        let reader: &'a BarePackage<'a> = self.reader;
        let Some(projection) = reader.exact_type_projections().get(subject) else {
            return Ok(None);
        };
        match projection {
            Ok(projection) => Ok(Some(projection.value_type())),
            Err(error) => match &error.stop {
                Some(stop) => Err(stop.clone()),
                None => Ok(None),
            },
        }
    }
}

impl<'a> Declarations<'a> for CheckedDeclarations<'a> {
    fn exact_identities(&self) -> &SelectedExactIdentities {
        self.identities
    }

    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    fn quantity_scope(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
    ) -> Option<&'a AdmittedUnitWorld<'a>> {
        if !core::ptr::eq(package, self.reader.package()) {
            return None;
        }
        self.quantity_scope
    }

    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    fn inferred_type(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        subject: &CheckedNodeId,
    ) -> Option<&'a ValueType> {
        if !core::ptr::eq(package, self.reader.package()) {
            return None;
        }
        self.exact_type(subject).ok().flatten()
    }

    fn nominal(&self, _key: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
        None
    }

    fn reference(
        &self,
        _site: DomainSite<'_, 'a>,
    ) -> Result<Option<ReferenceDomain<'a>>, ProofRefusal<'a>> {
        Ok(None)
    }

    fn population(
        &self,
        _site: DomainSite<'_, 'a>,
    ) -> Result<Option<(&'a ValueType, &'a filament_exact::PopulationId)>, ProofRefusal<'a>> {
        Ok(None)
    }
}

fn scalar_domain(domain: &ValueType) -> bool {
    matches!(
        domain,
        ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
    )
}
