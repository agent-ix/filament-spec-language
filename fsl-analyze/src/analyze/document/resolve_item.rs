// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

/// Read the checked claim's kind without building candidates or admitting
/// a subject. State graphs and hyper claims can lack requirement records.
#[implements("FSpec-FR-521-AC-2")]
pub(super) fn temporal_declaration(package: &CheckedPackage, name: &str) -> bool {
    let Some(node) = declarations(package).remove(name) else {
        return false;
    };
    let graph = package.checker_record();
    let mut kinds = graph
        .requirements()
        .iter()
        .filter(|(occurrence, _)| occurrence.node() == &node)
        .map(|(_, record)| record.requirements().kind());
    match kinds.next() {
        Some(kind) => kind == Capability::TemporalSatisfaction && kinds.all(|other| other == kind),
        None => {
            named_state_graph(package, name, &node).is_some()
                || graph
                    .checked()
                    .hyper_clauses()
                    .iter()
                    .any(|clause| clause.name() == name)
                || graph
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .any(|clause| clause.clause().name() == name)
        }
    }
}

#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
#[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
#[implements("FR-507-AC-1")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
pub(super) fn resolve_one_at_occurrence(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    occurrence: Option<OccurrenceKey>,
    exec: &EvalContext<'_>,
) -> ResolvedItem {
    resolve_one_at_occurrence_with_protocol_ordinals(
        ItemResolutionSubject { package, subject },
        index,
        selection,
        registry,
        binding,
        occurrence,
        &BTreeMap::new(),
        exec,
    )
}

#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
#[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
#[implements("FR-507-AC-1")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
#[implements("FSpec-FR-833-AC-7")]
#[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_one_at_occurrence_with_protocol_ordinals(
    resolution: ItemResolutionSubject<'_, '_>,
    index: RequestIndex,
    selection: &ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'_>,
    occurrence: Option<OccurrenceKey>,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
    exec: &EvalContext<'_>,
) -> ResolvedItem {
    let ItemResolutionSubject { package, subject } = resolution;
    let (name, node) = match resolve_named_claim_request(
        package,
        subject,
        index,
        selection,
        registry,
        binding,
        protocol_ordinals,
        exec,
    ) {
        Ok(resolved) => resolved,
        Err(settled) => return settled,
    };
    let state_graph = named_state_graph(package, name, &node);
    let named = selection.backend.as_deref().map(BackendId::new);
    let records = requirement_items(package, registry, named.as_ref());
    // FR-940 "Claim occurrence ordinals": an authored temporal clause is its
    // own `claim` occurrence of a node structurally equal clauses share, so
    // the name keys the whole occurrence, never the node's first.
    let claim = match occurrence {
        Some(occurrence) => Some(occurrence),
        None => match package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| clause.clause().name() == name)
        {
            Some(clause) => Some(OccurrenceKey::new(
                clause.identity().clone(),
                clause.claim().clone(),
            )),
            None => match claim_occurrence(package, &records, &node, Some(name), exec) {
                Ok(occurrence) => occurrence,
                Err(stop) => return ResolvedItem::SelectionStopped(stop.into(), None),
            },
        },
    };
    let Some(claim) = claim else {
        return selection.early_settlement(unknown_claim(index, name));
    };
    // A record keys the declaration, or the value clause a `Boolean`
    // function's name resolves to.
    let own: Vec<&fsl_route::request::RequirementItem> = records
        .iter()
        .filter(|record| record.node() == &node || record.occurrence() == &claim)
        .collect();
    let kind = match selection.kind.as_deref() {
        // FR-630 "Request item": a refinement item names kind `refinement`,
        // the `temporal-satisfaction` record S3 writes for the declaration
        // (FR-144).
        Some(REFINEMENT_KIND)
            if super::super::refinement_item::refinement_at(package, &claim).is_some() =>
        {
            Capability::TemporalSatisfaction
        }
        Some(label) => match capability_from_wire(label) {
            Ok(kind) => kind,
            Err(_) => return invalid_kind(index, Some(name), "unknown-kind"),
        },
        None => {
            let mut kinds: Vec<Capability> = Vec::new();
            for record in &own {
                if !kinds.contains(&record.kind()) {
                    kinds.push(record.kind());
                }
            }
            match kinds.as_slice() {
                [kind] => *kind,
                [] if selection.probabilistic_input.is_some()
                    || package
                        .checked()
                        .probabilistic_model()
                        .claims()
                        .iter()
                        .any(|claim| claim.name() == name) =>
                {
                    Capability::ProbabilisticSatisfaction
                }
                [] if state_graph.is_some()
                    || package
                        .checked()
                        .hyper_clauses()
                        .iter()
                        .any(|clause| clause.occurrence() == Some(&claim)) =>
                {
                    Capability::TemporalSatisfaction
                }
                _ => return invalid_kind(index, Some(name), "absent-kind"),
            }
        }
    };
    // A `composition` request cannot be serialized as a typed composition
    // item when its name resolves to an ordinary claim. Settle that
    // inapplicable kind before constructing the typed request echo.
    if kind == Capability::Composition {
        let item_kind = selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.item_kind)
            .map_or(ItemKind::Formula, |item_kind| item_kind.kind());
        let family = crate::claim_family::claim_family(package, item_kind, &claim);
        if family.is_none_or(|family| !capability_applies_to_declaration(kind, family)) {
            return inapplicable_kind(index, Some(name), kind, family);
        }
    }
    // FSpec FR-368: a refinement item's `abstract_subject.identity` names
    // the refinement's abstract model package.
    if let (Some(abstract_subject), Some(refinement)) = (
        selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.abstract_subject.as_ref()),
        super::super::refinement_item::refinement_at(package, &claim),
    ) {
        if abstract_subject.identity != refinement.facts().abstract_model_selection().identity {
            let mut detail = Map::new();
            detail.insert(
                "member".to_owned(),
                json!("temporal.abstract_subject.identity"),
            );
            return ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: has_activation_scope(kind),
                record: Box::new(TerminalRecord::disposition_invalid_request(
                    index,
                    CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    detail,
                )),
            };
        }
    }
    let protocol_analysis_kind = matches!(
        kind,
        Capability::LocalProjection | Capability::Realizability
    );
    let protocol_global_kind = kind == Capability::GlobalConformance;
    let assessed_root_draft = match recording_assessed_root(index, name, selection, kind, exec) {
        Ok(root) => root,
        Err(refused) => return refused.with_settlement_kind(kind),
    };
    let record = own.iter().find(|record| record.kind() == kind);
    let probabilistic =
        match super::resolve_probabilistic_selection(index, name, selection, package, &claim, kind)
        {
            Ok(item) => item,
            Err(refused) => return refused.with_settlement_kind(kind),
        };
    // FR-967: options are checked after kind admission and the
    // inapplicable-kind rule, which `analyze` applies to an item whose kind
    // does not apply to its claim's family, and before candidates.
    let item_kind = selection
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.item_kind)
        .map_or(ItemKind::Formula, |item_kind| item_kind.kind());
    let protocol_claim = protocol_of_clause(package, claim.node()).is_some();
    let protocol_deadlock = protocol_claim
        && kind == Capability::GlobalConformance
        && item_kind == ItemKind::DeadlockFreedom;
    let protocol_temporal_deadlock = protocol_claim
        && kind == Capability::TemporalSatisfaction
        && item_kind == ItemKind::DeadlockFreedom;
    let applies = protocol_deadlock
        || crate::claim_family::claim_family(package, item_kind, &claim)
            .is_some_and(|family| capability_applies_to_declaration(kind, family));
    let mut backend_options = selection.backend_options();
    let projection_role = if kind == Capability::LocalProjection {
        backend_options.remove("role")
    } else {
        None
    };
    if applies {
        let published_options = backend_options
            .iter()
            .filter(|(key, _)| {
                !protocol_analysis_kind || !matches!(key.as_str(), "role_knowledge" | "environment")
            })
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            registry,
            named.as_ref(),
            &published_options,
            selection.prove_pointer_index,
        ) {
            return refused.with_settlement_kind(kind);
        }
    }
    let route = RouteState {
        package,
        subject,
        index,
        selection,
        registry,
        binding,
        name,
        node,
        state_graph,
        claim: claim.clone(),
        kind,
        named: named.clone(),
        record: record.copied(),
        protocol_analysis_kind,
        probabilistic: probabilistic.as_ref(),
        backend_options: &backend_options,
        exec,
    };
    let (extent, mut candidates) = match route.select() {
        Ok(result) => result,
        Err(refused) => return refused.with_settlement_kind(kind),
    };
    if kind == Capability::TemporalSatisfaction
        && selection.prove_pointer_index.is_some()
        && selection.recording.is_none()
        && checked_record_temporal_clause(package, name)
        && matches!(&candidates, CandidateOutcome::Candidates(set) if !set.candidates().is_empty())
    {
        candidates =
            CandidateOutcome::Candidates(fsl_route::CandidateSet::none(kind, named.as_ref()));
    }
    let linked_smt = kind == Capability::TemporalSatisfaction
        && named
            .as_ref()
            .and_then(|backend| registry.descriptor(backend))
            .is_some_and(|descriptor| {
                descriptor.origin() == fsl_route::ProviderOrigin::Linked
                    && descriptor
                        .advertises()
                        .any(|(advertised, _)| advertised == kind)
                    && !descriptor.obligation_forms().is_empty()
            });
    let resolved = FinishState {
        package,
        subject,
        index,
        selection,
        binding,
        name,
        state_graph,
        claim,
        kind,
        named,
        linked_smt,
        protocol_analysis_kind,
        protocol_global_kind,
        protocol_deadlock,
        protocol_temporal_deadlock,
        protocol_claim,
        assessed_root_draft,
        probabilistic,
        backend_options,
        projection_role,
        exec,
    }
    .finish(extent, candidates);
    induction::source(package, registry, resolved).with_settlement_kind(kind)
}

/// Whether a checked temporal claim is over a record value rather than a
/// model reference. Record traces need an admitted recording for `prove`;
/// without one, there is no input on which a backend can establish the claim.
fn checked_record_temporal_clause(package: &CheckedPackage, name: &str) -> bool {
    package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == name)
        .is_some_and(|clause| {
            matches!(
                clause.clause().over().1,
                filament_exact::ValueType::Composite(_)
            )
        })
}

#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-55")]
#[implements("FR-940-AC-57")]
#[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
#[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
#[implements("FR-507-AC-1")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
#[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
#[allow(clippy::too_many_arguments)]
fn resolve_named_claim_request<'selection, 'binding>(
    package: &CheckedPackage,
    subject: &SubjectSelection,
    index: RequestIndex,
    selection: &'selection ItemSelection,
    registry: &Registry,
    binding: &SubjectBinding<'binding>,
    protocol_ordinals: &BTreeMap<filament_exact::NodeKey, Option<u64>>,
    exec: &EvalContext<'_>,
) -> Result<(&'selection str, filament_exact::NodeKey), ResolvedItem> {
    let Some(name) = selection.claim.as_deref() else {
        // FR-634: a claimless `simulation` item runs on the in-process
        // simulator over the request's subject.
        if let (Some(SIMULATION_KIND), Some(settings)) =
            (selection.kind.as_deref(), selection.simulation.as_ref())
        {
            return Err(ResolvedItem::Simulation(Box::new(
                super::super::SimulationItem {
                    index,
                    settings: settings.clone(),
                    subject: selection
                        .temporal
                        .as_ref()
                        .and_then(|temporal| temporal.subject.clone()),
                },
            )));
        }
        return Err(selection.early_settlement(ResolvedItem::Settled {
            claim_name: None,
            scoped: false,
            record: Box::new(TerminalRecord::disposition_unsupported(
                index,
                fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                Map::new(),
            )),
        }));
    };
    if let Some(resolved) = resolve_protocol_freedom(
        package,
        subject,
        index,
        selection,
        registry,
        name,
        protocol_ordinals,
        exec,
    ) {
        return Err(selection.settlement(resolved, Some(Capability::TemporalSatisfaction)));
    }
    if let Some(resolved) =
        resolve_schedule_claim(package, subject, index, selection, registry, name, exec)
    {
        return Err(selection.settlement(resolved, Some(Capability::Schedulability)));
    }
    // A model-derived item names its model alias, even when a declaration
    // happens to have the requested name. Protocol deadlock items instead
    // retain their authored protocol anchor.
    if selection
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.item_kind)
        .is_some_and(|kind| {
            matches!(
                kind.kind(),
                ItemKind::DeadlockFreedom | ItemKind::TimeLockFreedom
            )
        })
        && package.checked().protocol(name).is_none()
    {
        return Err(selection.early_settlement(
            resolve_derived(
                package, subject, index, selection, registry, binding, name, exec,
            )
            .unwrap_or_else(|| unknown_claim(index, name)),
        ));
    }
    let Some(node) = declarations(package).get(name).cloned() else {
        return Err(selection.early_settlement(
            resolve_derived(
                package, subject, index, selection, registry, binding, name, exec,
            )
            .unwrap_or_else(|| unknown_claim(index, name)),
        ));
    };
    Ok((name, node))
}

struct RouteState<'a, 'b> {
    package: &'a CheckedPackage,
    subject: &'a SubjectSelection,
    index: RequestIndex,
    selection: &'a ItemSelection,
    registry: &'a Registry,
    binding: &'a SubjectBinding<'b>,
    name: &'a str,
    node: filament_exact::NodeKey,
    state_graph: Option<&'a filament_checked::model::state_graph::CheckedStateGraphClaim>,
    claim: OccurrenceKey,
    kind: Capability,
    named: Option<BackendId>,
    record: Option<&'a fsl_route::request::RequirementItem>,
    protocol_analysis_kind: bool,
    probabilistic: Option<&'a super::super::ProbabilisticItem>,
    backend_options: &'a std::collections::BTreeMap<String, String>,
    exec: &'a EvalContext<'a>,
}

impl RouteState<'_, '_> {
    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-55")]
    #[implements("FR-940-AC-57")]
    #[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    #[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
    #[implements("FR-507-AC-1")]
    #[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    #[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
    fn select(self) -> Result<(ExtentClassification, CandidateOutcome), ResolvedItem> {
        let Self {
            package,
            subject,
            index,
            selection,
            registry,
            binding,
            name,
            node,
            state_graph,
            claim,
            kind,
            named,
            record,
            protocol_analysis_kind,
            probabilistic,
            backend_options,
            exec,
        } = self;
        let extent = match record {
            Some(record) => record.extent(),
            None if protocol_analysis_kind => ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            None if kind == Capability::ProbabilisticSatisfaction => package
                .checker_record()
                .probabilistic_claim_at(&claim)
                .map(|checked| {
                    ExtentClassification::of(
                        fsl_semantics::check::probabilistic_claim_requirements(
                            checked.claim(),
                            claim.node().clone(),
                        )
                        .extent(),
                    )
                })
                .unwrap_or(ExtentClassification::Bounded),
            None if kind == Capability::ValueValidity => {
                value_clause_extent(package, name, &node, &claim, exec)
                    .map_err(|stop| ResolvedItem::SelectionStopped(stop.into(), None))?
            }
            None => match hyper_clause_extent(package, &claim) {
                Ok(extent) => extent.unwrap_or(ExtentClassification::Bounded),
                Err(()) => {
                    return Err(ResolvedItem::Settled {
                        claim_name: Some(name.to_owned()),
                        scoped: false,
                        record: Box::new(TerminalRecord::disposition_failed(
                            index,
                            filament_semantic_value::catalog::InternalFault::new(
                                "hyper-requirements",
                                "requirement-record-reads",
                            )
                            .catalog_code(),
                        )),
                    });
                }
            },
        };
        let candidates = match &probabilistic {
            Some(item) => registry.candidates_for_evidence(
                kind,
                &ItemEvidence::Kind(item.evidence),
                named.as_ref(),
            ),
            None => record.map_or_else(
                || registry.candidates(kind, named.as_ref()),
                |record| record.candidates().clone(),
            ),
        };
        let candidates = if let Some(claim) = state_graph {
            registry.restrict_to_state_graph_form(
                registry.restrict_to_options_and_timing(
                    candidates,
                    backend_options,
                    timed(package),
                ),
                fsl_route::StateGraphFormKind::of(claim.form()),
            )
        } else if kind == Capability::TemporalSatisfaction {
            // FR-243, FR-635: `options.method` is negotiated against each
            // candidate's published values, so `digital-clocks` over a timed
            // subject reaches EN-1's digital-clock route and `zones` EN-6.
            registry.restrict_to_options_and_timing(
                candidates,
                backend_options,
                claim_timed(package, &claim, binding),
            )
        } else {
            candidates
        };
        // FR-962: an unnamed item the linked tie decides reaches the negotiator
        // with the one provider FR-489's claim-form rule selects.
        let model_subject = !selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.subject.as_ref())
            .unwrap_or(subject)
            .initial_states
            .is_empty();
        let candidates = crate::tie_rule::resolve_tie(
            package,
            &claim,
            kind,
            named.as_ref(),
            model_subject,
            candidates,
            exec.route(),
        )
        .map_err(|stop| ResolvedItem::SelectionStopped(stop.into(), None))?;
        // FR-173: no provider advertises an HP-4 form, so its item reaches the
        // negotiator with no candidate.
        let candidates = match package
            .checked()
            .hyper_clauses()
            .iter()
            .find(|clause| clause.occurrence() == Some(&claim))
            .filter(|_| kind == Capability::TemporalSatisfaction)
        {
            Some(clause)
                if clause.profile()
                    != filament_checked::model::temporal::TemporalProfile::InfiniteTrace
                    && clause.form().is_none() =>
            {
                // FR-173-AC-3 / FR-182 V-8: a profile with no decided form
                // has no engine route, just like an explicitly classified HP-4
                // form.
                CandidateOutcome::Candidates(fsl_route::CandidateSet::none(kind, named.as_ref()))
            }
            Some(clause) => match clause
                .form()
                .filter(|form| fsl_semantics::check::hyper_unsupported_reason(form).is_some())
            {
                Some(form) => fsl_route::request::requirement_candidates(
                    &fsl_semantics::family::Requirements::hyper_form(
                        fsl_semantics::family::ClaimExtent::Bounded,
                        &form,
                    ),
                    registry,
                    named.as_ref(),
                ),
                None => candidates,
            },
            None => candidates,
        };
        Ok((extent, candidates))
    }
}

struct FinishState<'a, 'b> {
    package: &'a CheckedPackage,
    subject: &'a SubjectSelection,
    index: RequestIndex,
    selection: &'a ItemSelection,
    binding: &'a SubjectBinding<'b>,
    name: &'a str,
    state_graph: Option<&'a filament_checked::model::state_graph::CheckedStateGraphClaim>,
    claim: OccurrenceKey,
    kind: Capability,
    named: Option<BackendId>,
    linked_smt: bool,
    protocol_analysis_kind: bool,
    protocol_global_kind: bool,
    protocol_deadlock: bool,
    protocol_temporal_deadlock: bool,
    protocol_claim: bool,
    assessed_root_draft: Option<fsl_replay::protocol_analysis::AssessedRootDraft>,
    probabilistic: Option<super::super::ProbabilisticItem>,
    backend_options: std::collections::BTreeMap<String, String>,
    projection_role: Option<String>,
    exec: &'a EvalContext<'a>,
}

impl FinishState<'_, '_> {
    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-55")]
    #[implements("FR-940-AC-57")]
    #[implements("FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    #[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
    #[implements("FR-507-AC-1")]
    #[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    #[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
    #[implements("FR-136-AC-15")]
    fn finish(self, extent: ExtentClassification, candidates: CandidateOutcome) -> ResolvedItem {
        let Self {
            package,
            subject,
            index,
            selection,
            binding,
            name,
            state_graph,
            claim,
            kind,
            named,
            linked_smt,
            protocol_analysis_kind,
            protocol_global_kind,
            protocol_deadlock,
            protocol_temporal_deadlock,
            protocol_claim,
            assessed_root_draft,
            probabilistic,
            backend_options,
            projection_role,
            exec,
        } = self;
        let temporal = selection.temporal.clone().unwrap_or_default();
        let protocol_analysis = if protocol_analysis_kind {
            match protocol_analysis_selection(
                index,
                name,
                selection,
                kind,
                projection_role.clone(),
                exec,
            ) {
                Ok(selection) => Some(selection),
                Err(refused) => return refused,
            }
        } else {
            None
        };
        let own_subject = temporal
            .subject
            .clone()
            .map_or_else(|| subject.clone(), |own| own.completed_by(subject));
        let protocol = if protocol_deadlock
            || protocol_temporal_deadlock
            || protocol_analysis_kind
            || protocol_global_kind
        {
            let owner = protocol_of_clause(package, claim.node());
            match (owner, own_subject.protocol.as_ref()) {
                (Some(owner), Some(selected)) if selected.protocol == owner.name() => {
                    match selected.binding(package, &own_subject.memory) {
                        Ok(binding) => Some(binding),
                        Err(refusal) => return refusal.settled(index, name),
                    }
                }
                // FR-896-AC-10: the deadlock-freedom item declines without a subject.protocol.
                (Some(_), None) if protocol_global_kind && !protocol_deadlock => None,
                (Some(_), _) if protocol_analysis_kind => {
                    return invalid_member(index, name, "temporal.subject.protocol");
                }
                (Some(_), _) => return invalid_value(index, name, "temporal.subject.protocol"),
                (None, _) => None,
            }
        } else if kind == Capability::TemporalSatisfaction
            && temporal
                .item_kind
                .is_none_or(|item_kind| item_kind.kind() == ItemKind::Formula)
            && package
                .checked()
                .temporal_clauses()
                .iter()
                .any(|clause| clause.identity() == claim.node())
        {
            match own_subject.protocol.as_ref() {
                Some(selected) => match selected.binding(package, &own_subject.memory) {
                    Ok(binding) => Some(binding),
                    Err(refusal) => return refusal.settled(index, name),
                },
                None => None,
            }
        } else {
            None
        };
        if let Some(claim) = state_graph {
            if let Some(refused) = sampling_refusal(index, name, claim, &temporal) {
                return refused;
            }
        }
        let protocol_bound =
            protocol.is_some() || (kind == Capability::GlobalConformance && protocol_claim);
        let hybrid_claim = kind == Capability::TemporalSatisfaction
            && package
                .checker_record()
                .hybrid_claim_sites()
                .iter()
                .any(|site| &site.identity == claim.node() && &site.claim == claim.origin());
        let refinement_operation_contract = kind == Capability::OperationContract
            && package
                .checker_record()
                .refinement_emitting(claim.node())
                .is_some();
        let hybrid_limits = match selection.hybrid.as_ref().filter(|_| hybrid_claim) {
            Some(member) => match fsl_replay::SolverBudget::read_hybrid(member) {
                Ok(limits) => limits,
                Err(_) => return invalid_member_cause(index, name, "hybrid", "invalid-value"),
            },
            None => fsl_replay::SolverBudget::default(),
        };
        let finite_hyper = if kind == Capability::TemporalSatisfaction {
            match package
                .checker_record()
                .finite_hyper_clauses()
                .iter()
                .find(|clause| clause.identity() == Some(claim.node()))
            {
                Some(clause) => match clause.checked_copy(exec.bounds(), exec.builder()) {
                    Ok(clause) => Some(clause),
                    Err(stop) => return ResolvedItem::SelectionStopped(stop.into(), None),
                },
                None => None,
            }
        } else {
            None
        };
        let form = if hybrid_claim {
            Some(ItemForm::Hybrid(super::super::HybridItem {
                proof_bounds: Vec::new(),
                limits: hybrid_limits,
                options: backend_options.clone(),
            }))
        } else if let Some(probabilistic) = probabilistic {
            Some(ItemForm::Probabilistic(probabilistic))
        } else if let Some(clause) = finite_hyper {
            Some(ItemForm::FiniteHyper(clause.into()))
        } else if kind == Capability::TemporalSatisfaction
            || kind == Capability::GlobalConformance
            || protocol_analysis_kind
        {
            let mut form = temporal_item(package, &claim, &temporal);
            form.pending_reductions.clone_from(&selection.reductions);
            form.protocol = protocol.clone();
            if let Some(refinement) = super::super::refinement_item::refinement_at(package, &claim)
            {
                if let Some(selected) = own_subject.protocol.as_ref() {
                    form.protocol = match selected.binding(package, &own_subject.memory) {
                        Ok(binding) => Some(binding),
                        Err(refusal) => return refusal.settled(index, name),
                    };
                }
                match refinement.facts().abstract_side() {
                    fsl_semantics::check::AbstractSide::Model => {
                        if form.abstract_protocol_selection.is_some() {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.protocol",
                            );
                        }
                    }
                    fsl_semantics::check::AbstractSide::Protocol { clause, dependency } => {
                        let Some(selection) = form.abstract_protocol_selection.as_ref() else {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.protocol",
                            );
                        };
                        let owner = match dependency {
                            Some(identity) => {
                                package.dependencies().get(identity).map(AsRef::as_ref)
                            }
                            None => Some(package),
                        };
                        let Some(owner) = owner else {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.identity",
                            );
                        };
                        let Some(protocol) = owner.checked().protocol(clause) else {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.protocol",
                            );
                        };
                        if selection.protocol != *clause
                            || selection.roles.len() != protocol.roles().len()
                            || protocol.roles().iter().any(|role| {
                                selection.roles.get(role.name()).is_none_or(|selected| {
                                    selected.kind != "model-binding"
                                        || role.model_selection().or_else(|| {
                                            role.context()
                                                .as_ref()
                                                .map(|context| context.original().package())
                                        }) != Some(selected.selection.as_str())
                                })
                            })
                        {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.protocol.roles",
                            );
                        }
                        let selected = match selection.binding(owner, &[]) {
                            Ok(selected) => selected,
                            Err(refusal) => return refusal.settled(index, name),
                        };
                        let Some(over) = selected.over else {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.protocol.over",
                            );
                        };
                        let Ok(memory) = fsl_eval::simulation::protocol::ResolvedMemory::resolve(
                            protocol,
                            &selected.memory,
                        ) else {
                            return invalid_member(
                                index,
                                name,
                                "temporal.abstract_subject.protocol",
                            );
                        };
                        form.abstract_protocol_binding = Some(fsl_replay::ProtocolBindingData {
                            protocol: selected.protocol,
                            roles: selected.roles,
                            memory,
                            over: super::super::protocol_item::over_instance(binding, &over),
                            capacities: selected.capacities,
                        });
                    }
                }
            }
            Some(ItemForm::Temporal(form))
        } else if refinement_operation_contract {
            Some(ItemForm::Temporal(temporal_item(
                package, &claim, &temporal,
            )))
        } else if kind == Capability::OperationContract
            && super::super::EngineBounds::source_invariant(package, &claim)
            && (selection.temporal.is_some() || selection.reductions.is_some())
        {
            let mut form = temporal_item(package, &claim, &temporal);
            form.pending_reductions.clone_from(&selection.reductions);
            Some(ItemForm::Temporal(form))
        } else {
            None
        };
        let mut routing_selection = selection.clone();
        if linked_smt {
            if let Some(limits) = routing_selection
                .temporal
                .as_mut()
                .and_then(|temporal| temporal.limits.as_mut())
            {
                limits.max_solver_steps = None;
                limits.max_solver_time = None;
            }
        }
        if refinement_operation_contract {
            if let Some(temporal) = routing_selection.temporal.as_mut() {
                temporal.abstract_subject = None;
            }
        }
        let claim_reads_time = claim_timed(package, &claim, binding);
        let single_existential = package.checked().hyper_clauses().iter().any(|clause| {
            clause.occurrence() == Some(&claim)
                && matches!(
                    clause.form(),
                    Some(filament_checked::model::hyper::HyperForm::SingleExistential)
                )
        });
        let item = ClaimItem {
            request_index: index,
            claim,
            kind,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: ItemOptions {
                required: selection.required.unwrap_or(true),
                max_cases: selection.check.map(|check| check.limits.max_cases),
                max_check_work: temporal.limits.and_then(|limits| limits.max_check_work),
                max_states: temporal.limits.and_then(|limits| limits.max_states),
                max_transitions: temporal.limits.and_then(|limits| limits.max_transitions),
                trace: selection.trace.as_ref().map(DocumentSelection::reference),
                traces: selection.traces.as_ref().map(DocumentSelection::reference),
                recording: selection
                    .recording
                    .as_ref()
                    .map(DocumentSelection::reference),
                assessed_root: assessed_root_draft
                    .as_ref()
                    .and(selection.assessed_root.as_ref())
                    .cloned(),
                assessed_root_draft,
                execution_instance: selection.execution_instance.clone(),
                workflow_bindings: selection.workflow_bindings.clone(),
                population: selection.population.clone(),
                assessment: selection.assessment,
                backend_options,
                protocol_analysis: protocol_analysis.map(|mut selection| {
                    selection.protocol = protocol.clone();
                    selection
                }),
                prove_authored_options: selection.prove_option_context(),
                prove_pointer_index: selection.prove_pointer_index,
            },
            form,
        };
        ResolvedItem::Claim(Box::new(ResolvedClaim {
            item,
            claim_name: name.to_owned(),
            candidates,
            unrouted: (if state_graph.is_some() {
                selection.unrouted_beyond_sampling()
            } else if hybrid_claim {
                // The `hybrid` member is read by the hybrid item itself.
                ItemSelection {
                    hybrid: None,
                    ..selection.clone()
                }
                .unrouted_routing_options(true, false)
            } else {
                routing_selection.unrouted_routing_options(
                    kind == Capability::TemporalSatisfaction,
                    single_existential,
                )
            } || (routing_selection.reductions.is_some()
                && kind != Capability::TemporalSatisfaction)
                || reads_no_clocks(claim_reads_time, &temporal)
                || (!protocol_bound
                    && temporal
                        .limits
                        .is_some_and(|limits| limits.sets_protocol_limits()))
                || !own_subject.same_model(subject)),
            subject: own_subject,
        }))
    }
}
