// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package state-clause resolution and EN-1 invariant admission.
use super::*;
use ix_trace_rs::implements;

#[implements("FSpec-FR-331-AC-75")]
pub(super) fn is_invariant(input: Option<&PackageModelInput<'_>>, claim: &OccurrenceKey) -> bool {
    input
        .and_then(|model| model.state_clause(claim.node(), claim.origin()))
        .is_some_and(|clause| clause.invariant)
}

impl<'r, 'a: 'r> ClaimReads<'_, 'r, 'a> {
    /// FR-625's item over the state clause `name` (`invariant`, `pre` or
    /// `post`), whose `claim_names` row is on `declaration`, as the source
    /// route's `resolve_one` resolves it: at the clause's node and `claim`
    /// occurrence, with the extent of its admitted requirement row, kind
    /// `operation-contract` unless the item names another, and, for an
    /// invariant over a model subject, FR-489's tie narrowed to EN-1
    /// (FR-962). Pre/post clauses retain their admitted operation-contract
    /// record for the shared contract checker.
    /// A default item with no model subject refuses the request.
    #[implements("FR-940-AC-28", "FR-940-AC-33")]
    pub(super) fn state_clause(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
    ) -> Result<Resolution<()>, PackageRunError> {
        let pending = |family| {
            PackageRunError::Pending(Box::new(PendingPackageFamily {
                item: Some(PendingPackageItem::contract(index, selection)),
                note: None,
                family,
                node: Some(declaration.clone()),
            }))
        };
        // FR-376 / FSpec FR-825: the admitted row carries S3's classified
        // extent and contract facts. Resolve that exact claim occurrence;
        // do not classify the source clause again. Read it before the EN-1
        // state-clause input: pre/post clauses have no EN-1 form, so looking
        // them up there first turns the expected pending package record into
        // an internal fault.
        let requirement_record_family = || PendingPackageFamily {
            item: Some(PendingPackageItem::contract(index, selection)),
            family: PendingFamily::OperationContractRequirementRecord,
            node: Some(declaration.clone()),
            note: Some(format!("`{name}` (claim occurrence {ordinal})")),
        };
        let pending_requirement_record =
            || PackageRunError::Pending(Box::new(requirement_record_family()));
        let row = self
            .package
            .requirement_items()
            .iter()
            .find(|row| {
                row.claim == *declaration
                    && row.kind == filament_contract_model::CapabilityKind::OperationContract
                    && row.occurrence.role == filament_contract_model::CheckedOccurrenceRole::Claim
                    && row.occurrence.ordinal == ordinal
            })
            .ok_or_else(&pending_requirement_record)?;
        let Some((record, extent)) = super::super::package_value::operation_contract_record(
            self.package,
            row,
            self.exec.bounds(),
            self.exec.builder(),
        )
        .map_err(|stop| self.stopped(stop))?
        else {
            return Err(pending_requirement_record());
        };
        // FR-940: an admitted record is a request item whatever its kind of
        // clause, so negotiation settles it before any evaluator is chosen.
        let claim = if record.invariant {
            let input = self
                .input
                .ok_or(PackageRunError::from(AnalyzeDocumentError::FaultAt(file!(), line!())))?;
            let key = self
                .node_key(declaration)?
                .ok_or(PackageRunError::from(AnalyzeDocumentError::FaultAt(file!(), line!())))?;
            let wanted = self.occurrence_key(key, "claim", ordinal)?;
            let Some(clause) = input.state_clause(wanted.node(), wanted.origin()) else {
                return Err(pending_requirement_record());
            };
            OccurrenceKey::new(clause.identity.clone(), clause.claim.clone())
        } else {
            // Pre/post clauses have no EN-1 input. Their admitted requirement
            // row still supplies the exact claim node and occurrence.
            let key = self
                .node_key(&row.claim)?
                .ok_or(PackageRunError::from(AnalyzeDocumentError::FaultAt(file!(), line!())))?;
            self.occurrence_key(key, "claim", ordinal)?
        };
        let extent = ExtentClassification::of(&extent);
        let own_subject = self.own_subject(index, selection)?;
        let kind = match selection.kind.as_deref() {
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
            None => Capability::OperationContract,
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.options.clone().unwrap_or_default();
        if capability_applies_to_declaration(kind, DeclarationFamily::StateModel) {
            if let Some(refused) = unknown_option(
                index,
                Some(name),
                self.registry,
                named.as_ref(),
                selection.options.as_ref().unwrap_or(&backend_options),
                selection.prove_pointer_index,
            ) {
                return Ok(Resolution::Settled(refused));
            }
        }
        let model_subject = !own_subject.initial_states.is_empty();
        if !self.explicit_items && kind == Capability::OperationContract && !model_subject {
            return Err(pending(PendingFamily::Declaration));
        }
        // EN-1 can decide only invariants, so pre/post requirement rows
        // cannot use the model-subject tie even when the request has one.
        let candidates = state_clause_tie(
            self.registry.candidates(kind, named.as_ref()),
            kind,
            named.as_ref(),
            model_subject && record.invariant,
        );
        let temporal = selection.temporal.clone().unwrap_or_default();
        let item = ClaimItem {
            request_index: index,
            claim,
            kind,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: None,
        };
        let unrouted = selection.unrouted()
            || selection.reductions.is_some()
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            (),
        ))
    }
}

/// FR-962's operation-contract tie rule for a package state clause. EN-1
/// decides an invariant over a model subject; pre/post clauses go to
/// `contract-checker` regardless of whether the subject has a model.
#[implements("FR-962-AC-1")]
fn state_clause_tie(
    candidates: CandidateOutcome,
    kind: Capability,
    named: Option<&BackendId>,
    model_subject: bool,
) -> CandidateOutcome {
    if named.is_some() || kind != Capability::OperationContract {
        return candidates;
    }
    if !model_subject {
        return fsl_route::tie::exclude_en1(candidates, kind, named, false);
    }
    let CandidateOutcome::Candidates(set) = &candidates else {
        return candidates;
    };
    let mut members: Vec<&str> = set
        .candidates()
        .iter()
        .map(|candidate| candidate.id().as_str())
        .collect();
    members.sort_unstable();
    let mut tied = [
        crate::contract_check::manifest::BACKEND_ID,
        crate::model_check::manifest::BACKEND_ID,
    ];
    tied.sort_unstable();
    if members != tied {
        return candidates;
    }
    match set.narrowed_to(&BackendId::new(crate::model_check::manifest::BACKEND_ID)) {
        Some(narrowed) => CandidateOutcome::Candidates(narrowed),
        None => candidates,
    }
}
