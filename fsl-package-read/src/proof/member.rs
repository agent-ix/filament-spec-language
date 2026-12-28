// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-owned inputs to the shared checked proof-member producer.

use filament_contract_model::{
    CheckedNodeId, SelectedExactIdentities, SelectedExactIdentity, SelectedModelUnionPayload,
};
use filament_exact::{
    Bounds as ExecutionBounds, PhysicalStop, Presence as ExactPresence, Stop, StorageBudget,
    StorageLease, ValueType,
};
use fsl_foundation::eval_storage::LeasedVec;
use fsl_foundation::exec::StorageOwner;
use fsl_proof_ir::{
    rule::RuleKind,
    shape::{
        AdmittedUnitWorld, Declarations, DeclaredArm, DeclaredField, DomainSite, FieldInput,
        Nominal, Presence, ProductDeclaration, QueryBinders, ReferenceDomain, SumDeclaration,
    },
    term::{
        original_reads, Bounds as ProofBounds, CallResult, Diagnostic, DiagnosticCode, Invocation,
        MemberOrigin, MemberSource, ProofRefusal, ReadSite,
    },
};
use ix_trace_rs::implements;

use super::{ProofJob, ProofSource, ProofTarget};
use crate::BarePackage;

/// One selected rule with its original checked reads and type owner.
///
/// This adapter borrows the same package reader that retains the joined
/// identities and exact type projections. It obtains the census from the
/// shared producer and projects every binding in its original order. The
/// producer validates each domain again against that same package before
/// preparing the program.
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

        let (subject, kind, invariant) = match target {
            ProofTarget::Rule { subject, kind, .. } => (*subject, *kind, None),
            ProofTarget::Invariant { subject, members } => {
                let initial = members.initial();
                (*subject, RuleKind::Initial, Some(initial))
            }
            _ => return Err(refuse()),
        };
        if job
            .selected_function_rule()
            .is_some_and(|selected| selected != kind)
        {
            return Err(refuse());
        }
        let selected = subject.occurrence();
        if !core::ptr::eq(selected.package(), original.package())
            || !core::ptr::eq(selected.original(), original.original())
            || !core::ptr::eq(selected.site(), original.site())
        {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }

        let source = match (job.source(), invariant) {
            (_, Some(member)) => MemberOrigin::Invariant(member),
            (ProofSource::Requirement(row), None) => MemberOrigin::Requirement(row),
            (ProofSource::Function(declaration), None) => {
                let function_site = declaration
                    .occurrences
                    .iter()
                    .find(|site| {
                        site.role == filament_contract_model::CheckedOccurrenceRole::Declaration
                    })
                    .ok_or_else(refuse)?;
                let declaration = super::Occurrence::from_checked(
                    original.package(),
                    &declaration.node_id,
                    function_site,
                )
                .ok_or_else(refuse)?;
                if kind == RuleKind::Value {
                    MemberOrigin::FunctionValueValidity {
                        declaration,
                        body: original,
                    }
                } else {
                    MemberOrigin::Function(declaration)
                }
            }
        };
        let census = original_reads(source, kind, original, &invocation, bounds, storage)?;
        let identities = reader
            .identities()
            .ok_or_else(|| Diagnostic::at(DiagnosticCode::ForeignOwner, original))?;
        let declarations = CheckedDeclarations::new(
            reader,
            identities,
            quantity_scope,
            original,
            bounds,
            storage,
        )?;
        let owner = StorageOwner::new(storage.clone(), "storage.builder_bytes");
        let mut reads = LeasedVec::new(&owner).map_err(ProofRefusal::Stopped)?;
        for binding in census.bindings() {
            let read = if binding.population_domain().is_some() {
                binding.project_population().map_err(ProofRefusal::from)?
            } else {
                let domain = declarations
                    .exact_type(binding.target())
                    .map_err(ProofRefusal::Stopped)?
                    .ok_or_else(refuse)?;
                binding.project(domain).map_err(ProofRefusal::from)?
            };
            reads.push(read).map_err(ProofRefusal::Stopped)?;
        }
        let condition = census.condition();
        let condition_domain = declarations
            .exact_type(condition.type_subject())
            .map_err(ProofRefusal::Stopped)?
            .ok_or_else(refuse)?;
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
            kind,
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
    /// The shared producer will refuse nested shapes when this reader cannot
    /// lend their original declarations. No alternate census is constructed.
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

    fn declarations(&'a self) -> &'a Self::Declarations {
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
    nominals: Vec<CheckedNominal<'a>>,
    _nominal_storage: Option<StorageLease>,
}

enum CheckedNominal<'a> {
    Product {
        key: filament_exact::NodeKey,
        declaration: super::Occurrence<'a>,
        tuple: bool,
        fields: Box<[DeclaredField<'a>]>,
    },
    Sum {
        key: filament_exact::NodeKey,
        declaration: super::Occurrence<'a>,
        arms: Box<[DeclaredArm<'a>]>,
    },
}

static CLOCK_REFERENCE: ValueType = ValueType::ClockReference;

fn declaration_occurrence<'a>(
    reader: &'a BarePackage<'a>,
    structural: &CheckedNodeId,
) -> Option<super::Occurrence<'a>> {
    let package = reader.package();
    let key = package.structural_key(structural)?;
    let declaration = package.resolved_graph().nodes.iter().find(|node| {
        package
            .structural_key(&node.node_id)
            .is_some_and(|candidate| candidate == key)
    })?;
    let site = declaration
        .occurrences
        .iter()
        .find(|site| {
            matches!(
                site.role,
                filament_contract_model::CheckedOccurrenceRole::Declaration
                    | filament_contract_model::CheckedOccurrenceRole::Generated
            )
        })?;
    super::Occurrence::from_checked(package, &declaration.node_id, site)
}

impl<'a> CheckedDeclarations<'a> {
    fn new(
        reader: &'a BarePackage<'a>,
        identities: &'a SelectedExactIdentities,
        quantity_scope: Option<&'a AdmittedUnitWorld<'a>>,
        original: super::Occurrence<'a>,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofRefusal<'a>> {
        let nominal_count = identities
            .source_record_rows()
            .count()
            .checked_add(identities.source_tuple_rows().count())
            .and_then(|count| count.checked_add(identities.source_union_rows().count()))
            .and_then(|count| count.checked_add(identities.model_union_rows().count()))
            .and_then(|count| {
                count.checked_add(
                    identities
                        .declaration_rows()
                        .filter(|row| {
                            matches!(&row.exact_identity, SelectedExactIdentity::Record(_))
                                && reader
                                    .exact_type_projections()
                                    .get(&row.structural_node)
                                    .is_some_and(|projection| {
                                        projection
                                            .as_ref()
                                            .is_ok_and(|projection| projection.record_view().is_some())
                                    })
                        })
                        .count(),
                )
            })
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
        let field_count = identities
            .source_record_rows()
            .map(|row| row.members.len())
            .chain(
                identities
                    .source_tuple_rows()
                    .map(|row| row.positions.len()),
            )
            .chain(identities.declaration_rows().filter_map(|row| {
                matches!(
                    &row.exact_identity,
                    SelectedExactIdentity::Record(_)
                )
                .then(|| {
                    reader
                        .exact_type_projections()
                        .get(&row.structural_node)
                        .and_then(|projection| projection.as_ref().ok())
                        .and_then(|projection| projection.record_view())
                        .map_or(0, |view| view.fields().len())
                })
            }))
            .chain(
                identities
                    .source_union_rows()
                    .flat_map(|row| row.members.iter().map(|member| member.payload.len())),
            )
            .chain(identities.model_union_rows().flat_map(|row| {
                row.cases.iter().map(|case| match case.payload {
                    SelectedModelUnionPayload::None => 0,
                    SelectedModelUnionPayload::Clock { .. } => 0,
                    SelectedModelUnionPayload::Data { .. } => 1,
                })
            }))
            .try_fold(0usize, |total, count| total.checked_add(count))
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
        let arm_count = identities
            .source_union_rows()
            .map(|row| row.members.len())
            .chain(identities.model_union_rows().map(|row| row.cases.len()))
            .try_fold(0usize, |total, count| total.checked_add(count))
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
        let bytes = nominal_count
            .checked_mul(core::mem::size_of::<CheckedNominal<'_>>())
            .and_then(|bytes| {
                field_count
                    .checked_mul(core::mem::size_of::<DeclaredField<'_>>())
                    .and_then(|fields| bytes.checked_add(fields))
            })
            .and_then(|bytes| {
                arm_count
                    .checked_mul(core::mem::size_of::<DeclaredArm<'_>>())
                    .and_then(|arms| bytes.checked_add(arms))
            })
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
        let nominal_storage = storage.reserve(u64::try_from(bytes).map_err(|_| {
            Stop::Physical(PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?)?;
        let mut nominals = Vec::new();
        nominals.try_reserve_exact(nominal_count).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: nominal_count
                    .saturating_mul(core::mem::size_of::<CheckedNominal<'_>>()),
            })
        })?;

        for row in identities.source_record_rows() {
            bounds.poll()?;
            let declaration = declaration_occurrence(reader, &row.structural_node)
                .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, original))?;
            let mut fields = Vec::new();
            fields.try_reserve_exact(row.members.len()).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: row
                        .members
                        .len()
                        .saturating_mul(core::mem::size_of::<DeclaredField<'_>>()),
                })
            })?;
            for (position, member) in row.members.iter().enumerate() {
                bounds.poll()?;
                let Some(position) = u32::try_from(position).ok() else {
                    return Err(Stop::Physical(PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Unrepresentable,
                    })
                    .into());
                };
                fields.push(DeclaredField {
                    identity: FieldInput::Named {
                        declaration,
                        name: &member.admitted_name,
                        position,
                    },
                    ty: member.value_type.as_deref().unwrap_or(&CLOCK_REFERENCE),
                    presence: match member.presence {
                        ExactPresence::Required => Presence::Required,
                        ExactPresence::Optional => Presence::OptionalNullable,
                    },
                });
            }
            nominals.push(CheckedNominal::Product {
                key: row.record_key.clone(),
                declaration,
                tuple: false,
                fields: fields.into_boxed_slice(),
            });
        }

        for row in identities.declaration_rows() {
            let SelectedExactIdentity::Record(key) = &row.exact_identity else {
                continue;
            };
            bounds.poll()?;
            let Some(Ok(projection)) = reader.exact_type_projections().get(&row.structural_node)
            else {
                continue;
            };
            let Some(view) = projection.record_view() else {
                continue;
            };
            let declaration = declaration_occurrence(reader, &row.structural_node)
                .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, original))?;
            let mut selected_fields_storage = storage.reserve(0)?;
            let selected_fields_bytes = view
                .fields()
                .len()
                .checked_mul(core::mem::size_of::<&ValueType>())
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    Stop::Physical(PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Unrepresentable,
                    })
                })?;
            selected_fields_storage.resize(selected_fields_bytes)?;
            let mut selected_fields = Vec::new();
            selected_fields
                .try_reserve_exact(view.fields().len())
                .map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: view
                            .fields()
                            .len()
                            .saturating_mul(core::mem::size_of::<&ValueType>()),
                    })
                })?;
            selected_fields.extend(view.fields().iter());
            selected_fields
                .sort_unstable_by(|left, right| left.ir_identity().cmp(right.ir_identity()));
            let mut fields = Vec::new();
            fields.try_reserve_exact(selected_fields.len()).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: selected_fields
                        .len()
                        .saturating_mul(core::mem::size_of::<DeclaredField<'_>>()),
                })
            })?;
            for (position, field) in selected_fields.into_iter().enumerate() {
                bounds.poll()?;
                fields.push(DeclaredField {
                    identity: FieldInput::Named {
                        declaration,
                        name: field.name(),
                        position: u32::try_from(position).map_err(|_| {
                            Stop::Physical(PhysicalStop::Capacity {
                                requested: filament_exact::Needed::Unrepresentable,
                            })
                        })?,
                    },
                    ty: field.value_type(),
                    presence: match field.presence() {
                        ExactPresence::Required => Presence::Required,
                        ExactPresence::Optional => Presence::OptionalNullable,
                    },
                });
            }
            drop(selected_fields_storage);
            nominals.push(CheckedNominal::Product {
                key: key.clone(),
                declaration,
                tuple: false,
                fields: fields.into_boxed_slice(),
            });
        }

        for row in identities.source_tuple_rows() {
            bounds.poll()?;
            let declaration = declaration_occurrence(reader, &row.structural_node)
                .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, original))?;
            let mut fields = Vec::new();
            fields.try_reserve_exact(row.positions.len()).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: row
                        .positions
                        .len()
                        .saturating_mul(core::mem::size_of::<DeclaredField<'_>>()),
                })
            })?;
            for member in &row.positions {
                bounds.poll()?;
                let position = u32::try_from(member.ordinal).map_err(|_| {
                    Stop::Physical(PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Unrepresentable,
                    })
                })?;
                fields.push(DeclaredField {
                    identity: FieldInput::Position {
                        declaration,
                        position,
                    },
                    ty: member.value_type.as_deref().unwrap_or(&CLOCK_REFERENCE),
                    presence: Presence::Required,
                });
            }
            nominals.push(CheckedNominal::Product {
                key: row.type_handle.clone(),
                declaration,
                tuple: true,
                fields: fields.into_boxed_slice(),
            });
        }

        for row in identities.source_union_rows() {
            bounds.poll()?;
            let declaration = declaration_occurrence(reader, &row.structural_node)
                .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, original))?;
            let mut arms = Vec::new();
            arms.try_reserve_exact(row.members.len()).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: row
                        .members
                        .len()
                        .saturating_mul(core::mem::size_of::<DeclaredArm<'_>>()),
                })
            })?;
            for member in &row.members {
                bounds.poll()?;
                let mut fields = Vec::new();
                fields
                    .try_reserve_exact(member.payload.len())
                    .map_err(|_| {
                        Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: member
                                .payload
                                .len()
                                .saturating_mul(core::mem::size_of::<DeclaredField<'_>>()),
                        })
                    })?;
                for (position, ty) in member.payload.iter().enumerate() {
                    bounds.poll()?;
                    fields.push(DeclaredField {
                        identity: FieldInput::Position {
                            declaration,
                            position: u32::try_from(position).map_err(|_| {
                                Stop::Physical(PhysicalStop::Capacity {
                                    requested: filament_exact::Needed::Unrepresentable,
                                })
                            })?,
                        },
                        ty,
                        presence: Presence::Required,
                    });
                }
                arms.push(DeclaredArm {
                    fields: std::borrow::Cow::Owned(fields.into_boxed_slice().into_vec()),
                });
            }
            nominals.push(CheckedNominal::Sum {
                key: row.type_handle.clone(),
                declaration,
                arms: arms.into_boxed_slice(),
            });
        }

        for row in identities.model_union_rows() {
            bounds.poll()?;
            let declaration = declaration_occurrence(reader, &row.structural_node)
                .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, original))?;
            let mut cases_storage = storage.reserve(0)?;
            let cases_bytes = row
                .cases
                .len()
                .checked_mul(core::mem::size_of::<&filament_contract_model::SelectedModelUnionCaseRow>())
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    Stop::Physical(PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Unrepresentable,
                    })
                })?;
            cases_storage.resize(cases_bytes)?;
            let mut cases = Vec::new();
            cases.try_reserve_exact(row.cases.len()).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: usize::try_from(cases_bytes).unwrap_or(usize::MAX),
                })
            })?;
            cases.extend(row.cases.iter());
            cases.sort_unstable_by_key(|case| case.position);
            let mut arms = Vec::new();
            arms.try_reserve_exact(cases.len()).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: cases
                        .len()
                        .saturating_mul(core::mem::size_of::<DeclaredArm<'_>>()),
                })
            })?;
            for case in cases {
                bounds.poll()?;
                let ty = match &case.payload {
                    SelectedModelUnionPayload::None => None,
                    SelectedModelUnionPayload::Clock { .. } => None,
                    SelectedModelUnionPayload::Data { original_type, .. } => {
                        Some(original_type.as_ref())
                    }
                };
                let mut fields = Vec::new();
                if let Some(ty) = ty {
                    fields.try_reserve_exact(1).map_err(|_| {
                        Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: core::mem::size_of::<DeclaredField<'_>>(),
                        })
                    })?;
                    fields.push(DeclaredField {
                            identity: FieldInput::Position {
                                declaration,
                                position: 0,
                            },
                            ty,
                            presence: Presence::Required,
                        });
                }
                arms.push(DeclaredArm {
                    fields: std::borrow::Cow::Owned(fields.into_boxed_slice().into_vec()),
                });
            }
            drop(cases_storage);
            nominals.push(CheckedNominal::Sum {
                key: row.type_handle.clone(),
                declaration,
                arms: arms.into_boxed_slice(),
            });
        }

        Ok(Self {
            reader,
            identities,
            quantity_scope,
            nominals,
            _nominal_storage: Some(nominal_storage),
        })
    }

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

    fn query_binder(
        &self,
        original: super::Occurrence<'a>,
        query: &'a filament_contract_model::CheckedTerm,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
    ) -> Result<Option<&'a CheckedNodeId>, ProofRefusal<'a>> {
        if !core::ptr::eq(original.package(), self.reader.package()) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }
        crate::original_query_binder(original, query, bounds, storage)
    }

    fn query_binders(
        &self,
        original: super::Occurrence<'a>,
        query: &'a filament_contract_model::CheckedTerm,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
    ) -> Result<QueryBinders<'a>, ProofRefusal<'a>> {
        if !core::ptr::eq(original.package(), self.reader.package()) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
        }
        crate::original_query_binders(original, query, bounds, storage)
    }

    fn nominal(&'a self, key: &filament_exact::NodeKey) -> Option<Nominal<'a>> {
        for nominal in &self.nominals {
            match nominal {
                CheckedNominal::Product {
                    key: selected,
                    declaration,
                    tuple,
                    fields,
                } if selected == key => {
                    return Some(Nominal::Product(
                        if *tuple {
                            ProductDeclaration::Tuple(*declaration)
                        } else {
                            ProductDeclaration::Record(*declaration)
                        },
                        fields,
                    ));
                }
                CheckedNominal::Sum {
                    key: selected,
                    declaration,
                    arms,
                } if selected == key => {
                    return Some(Nominal::Sum(SumDeclaration::Union(*declaration), arms));
                }
                _ => {}
            }
        }
        None
    }

    fn record_descendants(
        &self,
        ancestor: &filament_exact::NodeKey,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
        visit: &mut dyn FnMut(filament_exact::NodeKey) -> Result<(), ProofRefusal<'a>>,
    ) -> Result<bool, ProofRefusal<'a>> {
        let records = &self.reader.record_supertypes;
        if !records.contains_key(ancestor) {
            return Ok(false);
        }
        let capacity = records.len();
        let bytes = capacity
            .checked_mul(core::mem::size_of::<filament_exact::NodeKey>())
            .and_then(|bytes| bytes.checked_mul(2))
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                })
            })?;
        let scratch_storage = storage.reserve(bytes)?;
        let mut pending = Vec::new();
        let mut seen = Vec::new();
        pending.try_reserve_exact(capacity).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: usize::try_from(bytes).unwrap_or(usize::MAX),
            })
        })?;
        seen.try_reserve_exact(capacity).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: usize::try_from(bytes).unwrap_or(usize::MAX),
            })
        })?;
        for candidate in records.keys() {
            bounds.poll()?;
            if candidate == ancestor {
                continue;
            }
            pending.clear();
            seen.clear();
            pending.push(candidate.clone());
            seen.push(candidate.clone());
            let mut conforms = false;
            while let Some(current) = pending.pop() {
                bounds.poll()?;
                if let Some(supertypes) = records.get(&current) {
                    for parent in supertypes {
                        bounds.poll()?;
                        if parent == ancestor {
                            conforms = true;
                            break;
                        }
                        if records.contains_key(parent) && !seen.iter().any(|seen| seen == parent) {
                            seen.push(parent.clone());
                            pending.push(parent.clone());
                        }
                    }
                }
                if conforms {
                    break;
                }
            }
            if conforms {
                visit(candidate.clone())?;
            }
        }
        drop(scratch_storage);
        Ok(true)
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
