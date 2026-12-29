// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-961 step 4 and 5: settle the requirement items of a run call over the
//! run's registry, through the one settlement path `analyze` uses.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::{
    resolve_call_items, settle_run_with_checkpoint, settle_stopped_call, AnalyzeDocumentError,
    AnalyzeRun, CallItem, ItemSelection, Negotiate, SettledRun, SubjectSelection,
};
use fsl_analyze::analyze::{AnalyzeLimits, Engines, SourceProvision};
use fsl_package::AnalysisView;
use fsl_replay::CertificationPolicy;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use std::cell::{RefCell, RefMut};

use super::requirements::Requirements;
use super::{Result, RunCause};

/// What a run settles its call's requirement items with: the caller's
/// negotiator, the run's registry and the settlement's cancel handle.
pub(super) struct Settle<'n, 'a> {
    /// The caller's negotiator (FSpec FR-711).
    pub negotiator: RefCell<&'n mut dyn Negotiate>,
    /// The selected starting registry with the caller's providers added.
    pub engines: &'a Engines,
    /// The settlement's cancel handle.
    pub cancel: &'a Cancel,
    /// The original route clock, when the caller owns a finite deadline.
    pub deadline: Option<&'a super::analyze::deadline::RouteDeadline<'a>>,
    /// What the settlement has settled so far, for the caller to report
    /// when an interrupt stops it (FR-276).
    pub ledger: &'a fsl_analyze::analyze::document::SettledLedger,
    /// The interruption the caller already held when the run was called.
    /// The call's items are then settled as stopped and none is negotiated;
    /// [`Self::cancel`] is a handle that admits them.
    pub stopped: Option<filament_exact::CancelCause>,
}

impl Settle<'_, '_> {
    pub(super) fn negotiator(&self) -> RefMut<'_, dyn Negotiate> {
        RefMut::map(self.negotiator.borrow_mut(), |negotiator| &mut **negotiator)
    }

    /// The stopped settlement of a call's `items`, when the run was called
    /// with an interruption held.
    #[implements("FR-961-AC-5")]
    pub(super) fn stopped_call(
        &self,
        items: &[CallItem],
        function: &str,
        limits: &AnalyzeLimits,
    ) -> Option<Result<SettledRun>> {
        self.stopped.map(|cause| {
            settle_stopped_call(
                items,
                function,
                cause,
                self.engines,
                limits,
                fsl_replay::Operation::Analyze,
            )
            .map_err(document_cause)
        })
    }

    pub(super) fn checkpoint(
        &self,
        index: fsl_foundation::RequestIndex,
    ) -> Option<filament_exact::CancelCause> {
        self.deadline
            .and_then(|deadline| deadline.item_checkpoint(index))
    }
}

/// One requirement item of a call with the backend and options the run names
/// for it (FR-960 "Precedence"): the one decision both the program route and
/// the package route make for an item once its occurrence and request index
/// are known.
pub(super) fn call_item(
    claim: filament_semantic_value::provenance::OccurrenceKey,
    request_index: fsl_foundation::RequestIndex,
    wire: &serde_json::Value,
    selection: &Requirements,
) -> CallItem {
    let named = selection.named_for(wire);
    CallItem {
        claim,
        request_index,
        backend: named.backend.clone(),
        options: named.options.clone(),
    }
}

/// The requirement items of a call of `function` read from the admitted
/// package `view` (FR-961 step 4): the one item, default and named-backend
/// selection both routes settle over. The package route reads the package it
/// was handed; the program route reads the strict read-back of its own
/// emission, so neither consults the checked source graph.
pub(super) struct ValueCallItems {
    /// The items in admitted package order, each with its request index.
    pub items: Vec<CallItem>,
    /// The package route's item selections, parallel to `items`.
    pub selections: Vec<ItemSelection>,
}

/// Select the value-validity items `function` owns in `view`, naming each
/// with `requirements`' backend and options.
///
/// `requirements` has its document-held claims resolved; `original` is the
/// request as written, which an unknown claim is reported against.
///
/// # Errors
///
/// [`RunCause::UnknownRequirementClaim`] for an entry naming no item of the
/// call, before any item is negotiated; a typed refusal for a record of
/// another kind or one with no document-held identity; a fault when the
/// function has no single declaration.
#[implements("FR-621-AC-31")]
#[implements("FR-960-AC-5")]
pub(super) fn value_call_items(
    view: &dyn AnalysisView,
    graph: &mut fsl_package_base::wire_id::WireGraph,
    function: &str,
    requirements: &Requirements,
    original: &Requirements,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<ValueCallItems> {
    let bounds = route_ctx.bounds();
    let storage = route_ctx.builder();
    let owner = view
        .value_function(function)
        .ok_or(RunCause::AnalyzeFault)?
        .node;
    let owner = &owner;
    let mut items = Vec::new();
    let mut selections = Vec::new();
    let mut claims = Vec::new();
    for &position in view.value_validity_records_of(owner) {
        let row = view
            .requirement_items()
            .get(position)
            .ok_or(RunCause::AnalyzeFault)?;
        if row.kind != filament_contract_model::CapabilityKind::ValueValidity {
            return Err(unsupported_requirement_kind_cause());
        }
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            graph
                .key(&row.claim, route_ctx.bounds(), route_ctx.builder())
                .map_err(|error| wire_key_cause(error, route_ctx))?,
            filament_exact::Origin::construct(
                filament_exact::Role::construct(
                    "expression".to_owned(),
                    route_ctx.bounds(),
                    route_ctx.builder(),
                )
                .map_err(|stop| super::ctx_stop(route_ctx, stop))?,
                row.occurrence.ordinal,
                route_ctx.bounds(),
                route_ctx.builder(),
            )
            .map_err(|stop| super::ctx_stop(route_ctx, stop))?,
        );
        let wire = fsl_replay::claim_locus_wire(&claim).map_err(|_| RunCause::AnalyzeFault)?;
        let named = requirements.named_for(&wire);
        items.push(call_item(
            claim,
            fsl_foundation::RequestIndex::new(position),
            &wire,
            requirements,
        ));
        selections.push(ItemSelection {
            claim: Some(function.to_owned()),
            kind: Some("value-validity".to_owned()),
            backend: named
                .backend
                .as_ref()
                .map(|backend| backend.as_str().to_owned()),
            options: Some(named.options.clone()),
            ..ItemSelection::default()
        });
        claims.push(wire);
    }
    refuse_unknown_claims(&claims, requirements, original)?;
    Ok(ValueCallItems { items, selections })
}

fn unsupported_requirement_kind_cause() -> RunCause {
    RunCause::ClauseRequest {
        member: "call.requirements".to_owned(),
        reason: "unsupported requirement kind".to_owned(),
    }
}

/// FR-960 "Unknown claim": an `items` entry naming no item of the call
/// refuses the request before any item is negotiated, naming the claim as
/// supplied.
fn refuse_unknown_claims(
    claims: &[serde_json::Value],
    resolved: &Requirements,
    original: &Requirements,
) -> Result<()> {
    match resolved
        .items
        .iter()
        .position(|entry| !claims.contains(&entry.claim))
    {
        Some(position) => Err(RunCause::UnknownRequirementClaim {
            claim: original.items[position].claim.clone(),
        }),
        None => Ok(()),
    }
}

/// Settle the items of the call of `function` that `checked` was compiled
/// for, in FR-395's package order, under `selection`'s named backends.
///
/// The program is emitted and strictly read back. When that read is
/// complete, the items are selected from, and run over, the admitted package
/// by the one package settlement the package route uses; the emission and
/// read happen once, and the settlement reuses them. The checked source
/// graph settles only a program with no complete read-back: an emission that
/// survives as its graph alone (FR-940-AC-61/66), whose source item stays
/// available, or a read the settlement itself must report under its own
/// allowance. That fallback's `settle_run` emits and reads the package again
/// itself, because its read (`provider::read_package_with_graph`) takes no
/// emission from the caller.
///
/// # Errors
///
/// [`RunCause::UnknownRequirementClaim`] for an `items` entry whose claim
/// names no item of the call, before any item is negotiated; the analyze
/// settlement's refusal or fault otherwise.
#[implements("FR-1052-AC-10")]
#[implements("FR-621-AC-31")]
#[implements("FR-531-AC-69")]
#[allow(clippy::too_many_arguments)]
pub(super) fn settle_call(
    checked: &fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    selection: &Requirements,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    catalog: &fsl_semantics::library::bundle::DefinitionCatalog,
    limits: AnalyzeLimits,
    settle: &Settle<'_, '_>,
    certification: CertificationPolicy,
) -> Result<SettledRun> {
    let route_bounds = fsl_replay_spine::route::route_bounds(limits.value, settle.cancel);
    let mut route_ctx =
        fsl_replay_spine::route::route_ctx(&route_bounds, filament_eval::StorageLimits::default());
    let resolved = resolve_held_claims(
        checked,
        packages,
        (limits.subject.emit, limits.read),
        members.temporal_selections(),
        selection,
        &route_ctx,
    )?;
    let original = selection;
    let selection = resolved.as_ref();
    if let Some(read) = admitted_read(checked, members, packages, limits, settle.cancel)? {
        return settle_admitted_call(
            AdmittedCall {
                members,
                read: &read,
                packages,
                catalog,
                limits,
                certification,
            },
            selection,
            original,
            settle,
            &route_ctx,
        );
    }
    settle_source_call(
        checked,
        members,
        selection,
        original,
        packages,
        limits,
        settle,
        certification,
        &mut route_ctx,
    )
}

/// The strict read-back of `checked`'s own emission under the request's
/// Cancel, or `None` when the package has none: an emission only its graph
/// survives (FR-940-AC-61), a refusal the source settlement reports itself,
/// or an unreadable emission.
///
/// # Errors
///
/// What stopped the emission or the read: a stop is no refusal the source
/// settlement could report, and no second read replaces it.
fn admitted_read<'p>(
    checked: &'p fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: AnalyzeLimits,
    cancel: &Cancel,
) -> Result<Option<fsl_package::AdmittedPackageRead<'p>>> {
    admitted_read_of(
        checked.package(),
        members.temporal_selections(),
        packages,
        limits,
        cancel,
    )
}

/// [`admitted_read`] over a checked `package` and the clock `selections` its
/// emission carries: the one read-back every program route settles over.
pub(super) fn admitted_read_of<'p>(
    package: &'p fsl_package::CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: AnalyzeLimits,
    cancel: &Cancel,
) -> Result<Option<fsl_package::AdmittedPackageRead<'p>>> {
    let Ok(identity) = fsl_semantics::library::LibraryName::new(package.checked().package_name())
    else {
        return Ok(None);
    };
    let emission = match fsl_package::emit(
        package,
        &fsl_package::EmitRequest {
            temporal_selections: Some(selections),
            cancel: Some(cancel),
            ..fsl_package::EmitRequest::new(limits.subject.emit)
        }
        .analysis(),
    ) {
        fsl_package_base::AnalysisEmission::Complete(emission) => std::sync::Arc::new(emission),
        fsl_package_base::AnalysisEmission::Refused(fsl_package_base::EmitRefusal::Cancelled {
            cause,
        }) => {
            return Err(super::package_read_stop_cause(
                filament_exact::Stop::Cancelled { cause },
            ))
        }
        fsl_package_base::AnalysisEmission::GraphOnly { .. }
        | fsl_package_base::AnalysisEmission::Refused(_) => return Ok(None),
    };
    match fsl_package::read_evaluation_emission_under(
        package,
        &emission,
        identity,
        packages,
        limits.read,
        limits.subject.emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
        cancel,
    ) {
        Ok(read) => Ok(Some(read)),
        Err(refusal) => match refusal.stop() {
            Some(stop) => Err(super::package_read_stop_cause(stop.clone())),
            None => Ok(None),
        },
    }
}

/// What settling a call over its admitted read-back reads.
struct AdmittedCall<'a> {
    members: &'a fsl_replay::CallRequirements,
    read: &'a fsl_package::AdmittedPackageRead<'a>,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
    limits: AnalyzeLimits,
    certification: CertificationPolicy,
}

/// Select the call's items from the admitted read-back and settle them
/// through the package settlement, over the admitted package, the identity
/// and equality rows its own emission produced, and each library's own
/// admitted artifact with that library's own witnesses, on one native
/// allowance.
///
/// # Errors
///
/// As [`settle_call`]; a denied native charge is the typed stage-limit
/// refusal of its `i2.*` setting, never a fault.
fn settle_admitted_call(
    call: AdmittedCall<'_>,
    selection: &Requirements,
    original: &Requirements,
    settle: &Settle<'_, '_>,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<SettledRun> {
    use fsl_analyze::analyze::document::PackageRun;

    let AdmittedCall {
        members,
        read,
        packages,
        catalog,
        limits,
        certification,
        ..
    } = call;
    let mut graph = fsl_package_base::wire_id::WireGraph::read_package_bytes_bounded(
        read.canonical_bytes(),
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(|error| match error {
        fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
            super::ctx_stop(&route_ctx, stop)
        }
        fsl_package_base::wire_id::BoundedWireGraphError::Graph(_) => RunCause::AnalyzeFault,
    })?;
    let ValueCallItems { items, selections } = value_call_items(
        read,
        &mut graph,
        members.function(),
        selection,
        original,
        &route_ctx,
    )?;
    // The witness joins of the pass share the caller's one join allowance.
    let join = limits.read.native_join_owner();
    let supply =
        fsl_package::source_supply(read, route_ctx.bounds(), &join).map_err(supply_cause)?;
    let bare = supply
        .bare(read, route_ctx.bounds(), &join)
        .map_err(super::analyze::dependency_join_cause)?;
    if let Some(stopped) = settle.stopped_call(&items, members.function(), &limits) {
        return stopped;
    }
    let documents = DocumentProvision::new();
    let subject = SubjectSelection::default_over(&documents);
    fsl_analyze::analyze::document::settle_package_call_with_checkpoint(
        PackageRun {
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            package: &bare,
            package_bytes: read.canonical_bytes(),
            supply: fsl_replay::HandoffSupply {
                dependencies: supply.dependencies(),
                identities: supply.identity_bytes(),
                equality: None,
                definition_catalog: catalog,
            },
            binding: subject.binding(packages, &documents),
            subject,
            items: Some(&selections),
            engines: settle.engines,
            limits,
            certification,
            invocation: None,
            source_observation: None,
        },
        members.function(),
        &items,
        &mut *settle.negotiator(),
        settle.cancel,
        &|index| settle.checkpoint(index),
    )
    .map_err(package_settlement_cause)
}

/// The cause of a source acquisition whose witnesses could not be supplied:
/// a denied native charge is its `i2.*` stage limit; an acquisition that
/// retained no witness is the only internal fault.
pub(super) fn supply_cause(refusal: fsl_package::SourceSupplyRefusal) -> RunCause {
    match refusal {
        fsl_package::SourceSupplyRefusal::Native(failure) => super::analyze::dependency_join_cause(
            fsl_package_base::DependencyJoinRefusal::Native(failure),
        ),
        fsl_package::SourceSupplyRefusal::Incomplete(_) => RunCause::AnalyzeFault,
    }
}

/// The strict reader's refusal of a program's own complete emission, with the
/// reader's code, cause and pointer, as the analyze route reports it; a host
/// allocation failure and a refusal that is no input judgement keep their own
/// outcomes.
pub(super) fn read_refusal_cause(refusal: &fsl_package::ImportViewRefusal) -> RunCause {
    match fsl_package::PackageAdmissionRefusal::of_import_view(refusal, None) {
        Some(typed) => match typed.reader_failure.as_deref() {
            Some(fsl_package::PackageAdmissionReaderFailure::Stopped(stop)) => {
                super::package_read_stop_cause(stop.clone())
            }
            _ => RunCause::AnalyzeRefused(Box::new(fsl_analyze::analyze::AnalyzeRefusal::Package(
                typed,
            ))),
        },
        None => RunCause::AnalyzeFault,
    }
}

fn wire_key_cause(
    error: fsl_package_base::wire_id::WireIdError,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> RunCause {
    match error {
        fsl_package_base::wire_id::WireIdError::Stopped(stop) => {
            super::ctx_stop(route_ctx, stop)
        }
        _ => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::UnsupportedConstruct,
            cause: Some("not-yet-implemented".to_owned()),
            pointer: Some("/call/requirements".to_owned()),
            message: "value-validity-record-unresolved-holder: typed requirement references have no document-held identity".to_owned(),
        },
    }
}

/// A package form the package route does not read yet is the typed
/// `unsupported_construct/not-yet-implemented` refusal at `pointer`.
pub(super) fn pending_form_cause(refusal: &impl std::fmt::Display, pointer: &str) -> RunCause {
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::UnsupportedConstruct,
        cause: Some("not-yet-implemented".to_owned()),
        pointer: Some(pointer.to_owned()),
        message: refusal.to_string(),
    }
}

/// The cause of a package settlement's failure, the one mapping both routes
/// report with.
pub(super) fn package_settlement_cause(
    error: fsl_analyze::analyze::document::PackageRunError,
) -> RunCause {
    use fsl_analyze::analyze::document::PackageRunError;
    match error {
        PackageRunError::Document(error) => document_cause(error),
        other @ PackageRunError::Pending(_) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::UnsupportedConstruct,
            cause: Some("not-yet-implemented".to_owned()),
            pointer: Some("/call/requirements".to_owned()),
            message: other.to_string(),
        },
        PackageRunError::Input(form) => pending_form_cause(&form, "/call/requirements"),
        other => RunCause::ClauseRequest {
            member: "call.requirements".to_owned(),
            reason: other.to_string(),
        },
    }
}

fn document_cause(error: AnalyzeDocumentError) -> RunCause {
    super::analyze::analyze_document_cause(error)
}

/// A program with no complete admitted read-back keeps the checked source
/// graph's items and settlement (FR-940-AC-61/66).
#[allow(clippy::too_many_arguments)]
fn settle_source_call(
    checked: &fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    selection: &Requirements,
    original: &Requirements,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: AnalyzeLimits,
    settle: &Settle<'_, '_>,
    certification: CertificationPolicy,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<SettledRun> {
    let items = source_call_items(members, selection, original)?;
    if let Some(stopped) = settle.stopped_call(&items, members.function(), &limits) {
        return stopped;
    }
    let package = checked.package();
    let mut registry = fsl_route::Registry::new();
    for descriptor in settle.engines.registrations() {
        registry
            .register(descriptor.clone())
            .map_err(|_| RunCause::AnalyzeFault)?;
    }
    let resolved = resolve_call_items(package, members.function(), &items, &registry, ctx);
    let mut provision =
        SourceProvision::default().with_temporal_selections(members.temporal_selections().to_vec());
    for source in std::iter::once(checked.source()).chain(checked.libraries()) {
        provision.insert(source.reference(), source.text().as_bytes().to_vec());
    }
    let documents = DocumentProvision::new();
    let subject = SubjectSelection::default_over(&documents);
    let root = limits.route_root(settle.cancel);
    let mut owner = root.exec();
    let run = AnalyzeRun {
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        source_observation: None,
        selections: &[],
        package,
        binding: subject.binding(packages, &documents),
        provision,
        items: resolved,
        engines: settle.engines,
        limits,
        certification,
        invocation: None,
    };
    settle_run_with_checkpoint(
        run,
        &mut *settle.negotiator(),
        &mut owner,
        fsl_replay::Operation::Analyze,
        &|index| settle.checkpoint(index),
    )
    .map_err(document_cause)
}

/// The call's items as the checked source graph associated them (FR-395
/// "Association rule"), for a source package with no complete admitted read.
fn source_call_items(
    members: &fsl_replay::CallRequirements,
    selection: &Requirements,
    original: &Requirements,
) -> Result<Vec<CallItem>> {
    let claims = members
        .members()
        .iter()
        .map(|member| fsl_replay::claim_locus_wire(member.occurrence()))
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(|_| RunCause::AnalyzeFault)?;
    refuse_unknown_claims(&claims, selection, original)?;
    Ok(members
        .members()
        .iter()
        .zip(&claims)
        .map(|(member, claim)| {
            call_item(
                member.occurrence().clone(),
                member.request_index(),
                claim,
                selection,
            )
        })
        .collect())
}

/// The path segments of `claim`'s node that hold a `node` member, which is an
/// index segment of FSL FR-621's document-held form, with their position.
fn index_segments(claim: &serde_json::Value) -> Vec<(usize, &serde_json::Value)> {
    claim["node"]["path"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
        .filter_map(|(position, segment)| Some((position, segment.get("node")?)))
        .collect()
}

/// FR-960 "Inputs": an `items` claim is FSpec FR-331's structural spelling or
/// the document-held form a run outcome reports (FR-963, FSL FR-621 "Node ids
/// in an item"), each operand of the node's path an index segment
/// `{"node": i}` into the graph of the request's package. Resolve every claim
/// holding an index segment to its structural key through that graph
/// (`WireGraph::structural_value`, the one resolver) so it compares with the
/// call's own claims; a structural claim is kept as written.
///
/// # Errors
///
/// A package the strict reader refuses or that does not emit refuses as the
/// analyze route does; a malformed or out-of-range index segment refuses
/// `invalid-request` at that segment's `node` member; two entries naming one
/// claim in either form refuse at the later entry.
#[implements("FR-621-AC-31", "FR-960-AC-5")]
fn resolve_held_claims<'a>(
    checked: &fsl_replay::spine::CheckedUnit,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    (emit, read): (fsl_package_base::EmitLimits, fsl_package_base::V2ReadLimits),
    selections: &[fsl_package_base::TemporalClockSelection],
    selection: &'a Requirements,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<std::borrow::Cow<'a, Requirements>> {
    if selection
        .items
        .iter()
        .all(|entry| index_segments(&entry.claim).is_empty())
    {
        return Ok(std::borrow::Cow::Borrowed(selection));
    }
    let graph = fsl_analyze::analyze::DocumentGraphs::of_package_with_temporal_selections(
        checked.package(),
        packages,
        emit,
        read,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        route_ctx.bounds().cancel(),
        selections,
    )
    .map_err(|refusal| match refusal {
        fsl_analyze::analyze::AnalyzeRefusal::Document(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
        ) => super::ctx_stop(route_ctx, stop),
        fsl_analyze::analyze::AnalyzeRefusal::Document(
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
        ) => super::ctx_stop_record(record),
        refusal => RunCause::AnalyzeRefused(Box::new(refusal)),
    })?;
    resolve_held_claims_in(&graph, selection, route_ctx)
}

/// Resolve document-held selection claims against their admitted artifact's graph.
pub(super) fn resolve_held_claims_in<'a>(
    graph: &fsl_package_base::wire_id::WireGraph,
    selection: &'a Requirements,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<std::borrow::Cow<'a, Requirements>> {
    if selection
        .items
        .iter()
        .all(|entry| index_segments(&entry.claim).is_empty())
    {
        return Ok(std::borrow::Cow::Borrowed(selection));
    }
    let mut resolved = selection.clone();
    for (position, entry) in resolved.items.iter_mut().enumerate() {
        if index_segments(&entry.claim).is_empty() {
            continue;
        }
        let at = format!("/call/requirements/items/{position}/claim/node");
        let node = graph
            .structural_value_bounded(
                &entry.claim["node"],
                route_ctx.bounds(),
                route_ctx.builder(),
            )
            .map_err(|failure| match failure {
                fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                    super::ctx_stop(route_ctx, stop)
                }
                fsl_package_base::wire_id::BoundedWireGraphError::Graph(message) => {
                    let bad = index_segments(&entry.claim).into_iter().find(|(_, index)| {
                        index
                            .as_u64()
                            .and_then(|index| usize::try_from(index).ok())
                            .is_none_or(|index| index >= graph.keys().len())
                    });
                    RunCause::ClauseRequest {
                        member: bad.map_or_else(
                            || at.clone(),
                            |(segment, _)| format!("{at}/path/{segment}/node"),
                        ),
                        reason: message.to_string(),
                    }
                }
            })?;
        entry.claim["node"] = node;
    }
    for (position, entry) in resolved.items.iter().enumerate() {
        if resolved.items[..position]
            .iter()
            .any(|seen| seen.claim == entry.claim)
        {
            return Err(RunCause::ClauseRequest {
                member: format!("/call/requirements/items/{position}"),
                reason: "an entry repeats the claim of an earlier entry".to_owned(),
            });
        }
    }
    Ok(std::borrow::Cow::Owned(resolved))
}

#[cfg(test)]
mod tests {
    use super::{package_settlement_cause, unsupported_requirement_kind_cause};
    use crate::command::RunCause;
    use fsl_analyze::analyze::document::{AnalyzeDocumentError, PackageRunError};
    use ix_trace_rs::trace;

    #[trace("FR-621-AC-31")]
    #[test]
    fn unsupported_requirement_kind_message_has_no_debug_enum() {
        let cause = unsupported_requirement_kind_cause();
        let message = cause.to_string();
        assert!(
            message.contains("unsupported requirement kind"),
            "{message}"
        );
        assert!(!message.contains("ValueValidity"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
    }

    /// FR-940-AC-65: both routes report a failed package settlement with the
    /// one mapping: a refusal stays the analyze refusal and an internal fault
    /// stays an internal fault, never a malformed-request refusal.
    #[trace("FR-940-AC-65")]
    #[test]
    fn a_package_settlement_failure_keeps_its_own_typed_cause() {
        assert!(matches!(
            package_settlement_cause(PackageRunError::from(AnalyzeDocumentError::Fault)),
            RunCause::AnalyzeFault
        ));
        assert!(matches!(
            package_settlement_cause(PackageRunError::from(AnalyzeDocumentError::from(
                fsl_analyze::analyze::AnalyzeRefusal::InvocationRequired
            ))),
            RunCause::AnalyzeRefused(_)
        ));
    }
}
