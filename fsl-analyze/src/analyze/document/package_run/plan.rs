// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan steps borrow the invocation's existing package input and adapters.

use super::*;

pub(crate) struct PlanStep<'a> {
    pub input: &'a PackageModelInput<'a>,
    pub bytes: &'a [u8],
    pub supply: fsl_replay::HandoffSupply<'a>,
    pub binding: &'a SubjectBinding<'a>,
    pub node: &'a fsl_package::VerificationPlanNode,
    pub claim: &'a OccurrenceKey,
    pub index: RequestIndex,
    pub backend: Option<BackendId>,
    pub backend_options: BTreeMap<String, String>,
    pub certification: fsl_replay::CertificationPolicy,
}

pub(crate) fn settle_plan_step(
    step: PlanStep<'_>,
    engines: &Engines,
    registry: &Registry,
    negotiate: &dyn Negotiate,
    limits: AnalyzeLimits,
    cancel: &Cancel,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<TerminalRecord, PackageRunError> {
    let PlanStep {
        input,
        bytes,
        supply,
        binding,
        node,
        claim,
        index,
        backend,
        backend_options,
        certification,
    } = step;
    let bound = node
        .bound
        .as_deref()
        .map(str::parse::<u64>)
        .transpose()
        .map_err(|_| AnalyzeDocumentError::Fault)?;
    let subject = SubjectSelection {
        initial_states: binding
            .initial
            .iter()
            .map(|reference| super::super::DocumentSelection {
                authority: reference.authority.clone(),
                identity: reference.identity.clone(),
            })
            .collect(),
        universes: binding
            .universes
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
    let reads = ClaimReads {
        package: input.package(),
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
    };
    let (mut resolved, route, family) =
        match reads.selected_claim(index, &node.name, claim, &selection)? {
            Resolution::Claim(claim, route) => {
                let family = route
                    .as_ref()
                    .map_or(DeclarationFamily::Value, Route::family);
                (*claim, route, family)
            }
            Resolution::Settled(ResolvedItem::Settled { record, .. }) => return Ok(*record),
            Resolution::Settled(_) => return Err(AnalyzeDocumentError::Fault.into()),
        };
    resolved.item.extent = if bound.is_some() {
        ExtentClassification::Bounded
    } else {
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        }
    };
    resolved.item.options.max_cases = bound.and_then(std::num::NonZeroU64::new);
    resolved.item.options.required = true;
    let (disposition, diagnostic) = negotiate.negotiate(&resolved.item, &resolved.candidates);
    let negotiated = NegotiatedItem {
        item: resolved.item,
        disposition,
        diagnostic,
    };
    let work = WorkInputs {
        engines,
        admitted: Some(std::sync::Arc::new(
            crate::provider::AdmittedProviderPackage {
                name: input.package().package().name().to_owned(),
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
        declared_mismatches: &BTreeMap::new(),
        invocation: None,
        source_observation: None,
        streamed: None,
    };
    let records = super::super::super::analyze_items_with_diagnostics(
        engines,
        vec![work.item(route, &negotiated)],
        cancel,
        certification,
        limits.diagnostics,
        output_admission,
    )
    .map_err(AnalyzeDocumentError::from)?;
    let (records, _, _) = super::super::super::split_records_over_retaining(records, None);
    records
        .into_iter()
        .next()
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
            Self::Clause { .. } | Self::Deadlock | Self::StateGraph(_) | Self::Hyper(_) => {
                DeclarationFamily::TemporalTrace
            }
        }
    }
}

impl<'r, 'a: 'r> ClaimReads<'r, 'a> {
    fn selected_claim(
        &self,
        index: RequestIndex,
        name: &str,
        claim: &OccurrenceKey,
        selection: &ItemSelection,
    ) -> Result<Resolution<Option<Route<'r>>>, PackageRunError> {
        let declaration = self
            .package
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| self.package.node_key(&node.node_id).as_ref() == Some(claim.node()))
            .ok_or(AnalyzeDocumentError::Fault)?;
        if self
            .input
            .is_some_and(|input| input.state_clause(claim.node(), claim.origin()).is_some())
        {
            return self
                .state_clause(
                    index,
                    name,
                    &declaration.node_id,
                    claim.origin().ordinal(),
                    selection,
                )
                .map(|resolved| resolved.map(|()| Some(Route::StateClause)));
        }
        if self
            .package
            .clause_names()
            .iter()
            .any(|row| self.package.node_key(&row.declaration).as_ref() == Some(claim.node()))
        {
            return self.clause(index, name, claim, selection).map(|resolved| {
                resolved.map(|route| {
                    Some(Route::Clause {
                        subject: route.subject,
                        protocol: route.protocol,
                    })
                })
            });
        }
        self.value(index, name, selection, Some(claim))
            .map(|resolved| {
                resolved.map(|target| target.map(|target| Route::Value(Box::new(target))))
            })
    }
}

impl<R> Resolution<R> {
    fn map<T>(self, map: impl FnOnce(R) -> T) -> Resolution<T> {
        match self {
            Self::Claim(claim, route) => Resolution::Claim(claim, map(route)),
            Self::Settled(record) => Resolution::Settled(record),
        }
    }
}
