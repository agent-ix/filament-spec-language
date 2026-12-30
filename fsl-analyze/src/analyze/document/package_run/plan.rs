// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan steps borrow the invocation's existing package input and adapters.

use super::*;
use ix_trace_rs::implements;

pub(crate) struct PlanStep<'a> {
    pub input: &'a PackageModelInput<'a>,
    pub bytes: &'a [u8],
    pub supply: fsl_replay::HandoffSupply<'a>,
    pub binding: &'a SubjectBinding<'a>,
    pub node: &'a fsl_package::VerificationPlanNode,
    pub claim: &'a OccurrenceKey,
    pub declaring: &'a BarePackage<'a>,
    pub declaration: &'a CheckedNodeId,
    pub callable: Option<&'a filament_contract_model::CheckedSemanticNodeV2>,
    pub index: RequestIndex,
    pub backend: Option<BackendId>,
    pub backend_options: BTreeMap<String, String>,
    pub certification: fsl_replay::CertificationPolicy,
    pub seed: Option<u64>,
    pub bound: Option<u64>,
}

#[ix_trace_rs::string_edge]
#[implements("FR-1039-AC-20", "FR-753-AC-9", "FR-753-AC-10", "FR-753-AC-11")]
#[implements("FR-941-AC-15")]
#[implements("FSpec-FR-347-AC-4")]
pub(crate) fn settle_plan_step(
    step: PlanStep<'_>,
    engines: &Engines,
    registry: &Registry,
    negotiate: &mut dyn Negotiate,
    limits: AnalyzeLimits,
    cancel: &Cancel,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Option<TerminalRecord>, PackageRunError> {
    let PlanStep {
        input,
        bytes,
        supply,
        binding,
        node,
        claim,
        declaring,
        declaration,
        callable,
        index,
        backend,
        backend_options,
        certification,
        seed,
        bound,
    } = step;
    let subject = SubjectSelection {
        initial_states: binding
            .initial
            .iter()
            .map(|reference| super::super::DocumentSelection {
                authority: reference.authority.clone(),
                identity: reference.identity.clone(),
            })
            .collect(),
        ..SubjectSelection::default()
    };
    let mut selection = ItemSelection {
        kind: Some(node.method.kind.clone()),
        backend: backend.as_ref().map(|backend| backend.as_str().to_owned()),
        options: Some(backend_options.clone()),
        ..ItemSelection::default()
    };
    if node.method.name == "model_check" {
        selection.temporal = Some(super::super::TemporalSelection {
            max_depth: bound.map(|value| super::super::RequestCount { value: Some(value) }),
            ..super::super::TemporalSelection::default()
        });
    }
    if matches!(
        node.method.name.as_str(),
        "probabilistic_exact" | "probabilistic_statistical"
    ) {
        let statistical = node.method.name == "probabilistic_statistical";
        selection.probabilistic_input = Some(super::super::ProbabilisticSelectionInput {
            selection: Ok(super::super::ProbabilisticSelection {
                evidence: Some(if statistical { "statistical" } else { "exact" }.to_owned()),
                seed: statistical.then(|| seed.unwrap_or(0).to_string()),
                ..super::super::ProbabilisticSelection::default()
            }),
            stated_limits: Vec::new(),
        });
    }
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let reads = ClaimReads {
        exec: &exec,
        package: declaring,
        input: Some(input),
        package_bytes: bytes,
        supply,
        binding,
        limits,
        subject: &subject,
        registry,
        explicit_items: true,
        invocation: None,
        source_observation: None,
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
    };
    let (mut resolved, route, family) = match reads.selected_claim(
        index,
        &node.name,
        declaration,
        callable,
        claim,
        node.claim.occurrence.role.clone(),
        &selection,
    )? {
        Resolution::Claim(claim, route) => {
            let family = route
                .as_ref()
                .map_or(DeclarationFamily::Value, Route::family);
            (*claim, route, family)
        }
        Resolution::Settled(ResolvedItem::Settled { record, .. }) => return Ok(Some(*record)),
        Resolution::Settled(ResolvedItem::SettledClaim { record, .. }) => return Ok(Some(*record)),
        Resolution::Settled(_) => return Err(AnalyzeDocumentError::Fault.into()),
    };
    if capability_wire(resolved.item.kind) != node.method.kind
        || !capability_applies_to_declaration(resolved.item.kind, family)
    {
        return Ok(None);
    }
    resolved.item.extent = if bound.is_some() {
        ExtentClassification::Bounded
    } else {
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        }
    };
    resolved.item.options.max_cases = bound.and_then(std::num::NonZeroU64::new);
    resolved.item.options.required = true;
    if node.method.name == "hybrid_solver" {
        let fairness: std::collections::BTreeSet<_> = match &resolved.item.form {
            Some(ItemForm::Temporal(form)) => form
                .fairness
                .iter()
                .map(|constraint| constraint.kind())
                .collect(),
            _ => Default::default(),
        };
        resolved.item.form = Some(ItemForm::Hybrid(super::super::super::HybridItem::default()));
        resolved.candidates = registry.candidates_for_temporal_dynamics(
            resolved.item.kind,
            resolved.item.backend.as_ref(),
            &fairness,
            &Default::default(),
            true,
        );
        resolved.item.candidates = candidate_list(&resolved.candidates);
    }
    let bounds = exec.bounds();
    let (disposition, diagnostic) = negotiate
        .negotiate(
            &resolved.item,
            &resolved.candidates,
            bounds,
            exec.builder(),
            bounds.cancel(),
        )
        .map_err(|stop| super::super::stopped(&exec, stop))?;
    let negotiated = NegotiatedItem {
        item: resolved.item,
        disposition,
        diagnostic,
    };
    let operation_contract_type_aliases = BTreeMap::new();
    let work = WorkInputs {
        engines,
        exec: &exec,
        admitted: Some(std::sync::Arc::new(
            crate::provider::AdmittedProviderPackage {
                checked: input.package().package(),
                handoff: (input.package(), supply),
                bytes: bytes.to_vec(),
                dependencies: supply
                    .dependencies
                    .iter()
                    .map(|dependency| fsl_replay::HybridProcessDependency {
                        identity: dependency.identity.clone(),
                        package: dependency.bytes.to_vec(),
                    })
                    .collect(),
            },
        )),
        input,
        package_bytes: bytes,
        supply,
        binding,
        limits,
        family: &|_, _| Some(family),
        inputs: &BTreeMap::new(),
        operation_contract_type_aliases: &operation_contract_type_aliases,
        invocation: None,
        source_observation: None,
        streamed: None,
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
    };
    let analyzed_item = work.item(route, &negotiated, cancel);
    drop(work);
    drop(reads);
    let records = super::super::super::analyze_items_with_diagnostics(
        engines,
        vec![analyzed_item],
        cancel,
        &exec,
        certification,
        limits.diagnostics,
        output_admission,
    )
    .map_err(AnalyzeDocumentError::from)?;
    let (records, _, _) = super::super::super::split_records_over_retaining(records, None, &exec);
    records
        .into_iter()
        .next()
        .map(Some)
        .ok_or_else(|| AnalyzeDocumentError::Fault.into())
}

impl Route<'_> {
    fn family(&self) -> DeclarationFamily {
        match self {
            Self::Value(_) => DeclarationFamily::Value,
            Self::StateClause | Self::OperationContract(_) => DeclarationFamily::StateModel,
            Self::Probability => DeclarationFamily::Probabilistic,
            Self::Schedule(_) => DeclarationFamily::RealTime,
            Self::Refinement(_) | Self::Relation(_) => DeclarationFamily::RelationClaim,
            Self::ProtocolFreedom { .. } | Self::ProtocolAnalysis | Self::SuppliedProtocol(_) => {
                DeclarationFamily::Protocol
            }
            Self::Clause { .. }
            | Self::Deadlock
            | Self::TimeLock(_)
            | Self::StateGraph(_)
            | Self::Hyper(_) => DeclarationFamily::TemporalTrace,
        }
    }
}

impl<'r, 'a: 'r> ClaimReads<'_, 'r, 'a> {
    #[implements("FR-753-AC-9")]
    fn selected_claim(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        callable: Option<&filament_contract_model::CheckedSemanticNodeV2>,
        claim: &OccurrenceKey,
        role: filament_contract_model::CheckedOccurrenceRole,
        selection: &ItemSelection,
    ) -> Result<Resolution<Option<Route<'r>>>, PackageRunError> {
        let declaration = self
            .package
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == *declaration)
            .ok_or(AnalyzeDocumentError::Fault)?;
        let ordinal = claim.origin().ordinal();
        let function_name = callable
            .and_then(|callable| callable.declaration.as_ref())
            .map(|declaration| {
                declaration
                    .qualified_name
                    .iter()
                    .map(AsRef::as_ref)
                    .collect::<Vec<&str>>()
                    .join("::")
            });
        let selected = if self
            .input
            .is_some_and(|input| input.state_clause(claim.node(), claim.origin()).is_some())
        {
            Named::StateClause {
                index,
                name,
                declaration: declaration.node_id.clone(),
                ordinal,
                selection,
            }
        } else if self
            .package
            .clause_names()
            .iter()
            .any(|row| row.declaration == declaration.node_id)
        {
            Named::Clause {
                index,
                name,
                claim: claim.clone(),
                selection,
            }
        } else if declaration.semantic_form.as_ref()
            == filament_contract_model::ClaimForm::ProbabilisticClaim.as_wire()
        {
            Named::Probability {
                index,
                name,
                declaration: declaration.node_id.clone(),
                ordinal,
                selection,
            }
        } else if declaration.semantic_form.as_ref()
            == filament_contract_model::ClaimForm::Hyperproperty.as_wire()
        {
            Named::Hyper {
                index,
                name,
                declaration: declaration.node_id.clone(),
                ordinal,
                selection,
            }
        } else if declaration.step_relation_body().is_some() {
            Named::Relation {
                index,
                name,
                declaration: declaration.node_id.clone(),
                ordinal,
                selection,
            }
        } else if matches!(
            self.package.package().term(&declaration.node_id),
            Some(filament_contract_model::CheckedTerm::Refinement { .. })
        ) {
            Named::Refinement {
                index,
                name,
                declaration: declaration.node_id.clone(),
                selection,
            }
        } else if is_schedulability(self.package, &declaration.node_id) {
            Named::Schedule {
                index,
                name,
                declaration: declaration.node_id.clone(),
                ordinal,
                selection,
            }
        } else if is_state_graph(self.package, &declaration.node_id) {
            Named::StateGraph {
                index,
                name,
                declaration: declaration.node_id.clone(),
                ordinal,
                selection,
            }
        } else {
            let function_name = function_name.as_deref().ok_or_else(|| {
                PackageRunError::Pending(Box::new(PendingPackageFamily {
                    item: Some(PendingPackageItem::new(
                        index,
                        name,
                        Capability::ValueValidity,
                    )),
                    note: Some("callable-declaration-name".to_owned()),
                    family: PendingFamily::Declaration,
                    node: None,
                }))
            })?;
            Named::Value {
                index,
                name,
                function_name,
                claim: Some(claim.clone()),
                role: Some(role),
                selection,
            }
        };
        self.resolve_named(selected)
    }
}

impl<R> Resolution<R> {
    pub(super) fn map_settled(self, map: impl FnOnce(ResolvedItem) -> ResolvedItem) -> Self {
        match self {
            Self::Claim(claim, route) => Self::Claim(claim, route),
            Self::Settled(record) => Self::Settled(map(record)),
        }
    }

    pub(super) fn map<T>(self, map: impl FnOnce(R) -> T) -> Resolution<T> {
        match self {
            Self::Claim(claim, route) => Resolution::Claim(claim, map(route)),
            Self::Settled(record) => Resolution::Settled(record),
        }
    }
}
