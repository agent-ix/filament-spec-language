// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-961 step 4 and 5: settle the requirement items of a run call over the
//! run's registry, through the one settlement path `analyze` uses.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::{
    resolve_call_items, settle_run, AnalyzeDocumentError, AnalyzeRun, CallItem, ItemSelection,
    Negotiate, SettledRun, SubjectSelection,
};
use fsl_analyze::analyze::{AnalyzeLimits, Engines, SourceProvision};
use fsl_package::AnalysisView;
use fsl_replay::CertificationPolicy;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;

use super::requirements::Requirements;
use super::{Result, RunCause};

/// What a run settles its call's requirement items with: the caller's
/// negotiator, the run's registry and the settlement's cancel handle.
pub(super) struct Settle<'a> {
    /// The caller's negotiator (FSpec FR-711).
    pub negotiate: &'a dyn Negotiate,
    /// `Engines::fsl()` with the caller's providers registered beside it.
    pub engines: &'a Engines,
    /// The settlement's cancel handle.
    pub cancel: &'a Cancel,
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
    graph: &mut fsl_semantics::check::wire_id::WireGraph,
    function: &str,
    requirements: &Requirements,
    original: &Requirements,
) -> Result<ValueCallItems> {
    let declarations = view.declared_names();
    let owners = declarations
        .iter()
        .filter(|(name, _)| name == function)
        .collect::<Vec<_>>();
    let [(_, owner)] = owners.as_slice() else {
        return Err(RunCause::AnalyzeFault);
    };
    let mut items = Vec::new();
    let mut selections = Vec::new();
    let mut claims = Vec::new();
    for &position in view.value_validity_records_of(owner) {
        let row = view
            .requirement_items()
            .get(position)
            .ok_or(RunCause::AnalyzeFault)?;
        if row.kind != filament_contract_model::CapabilityKind::ValueValidity {
            return Err(RunCause::ClauseRequest {
                member: "call.requirements".to_owned(),
                reason: format!("unsupported requirement kind: {:?}", row.kind),
            });
        }
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            graph.key(&row.claim).map_err(|_| RunCause::AnalyzePackage {
                code: fsl_foundation::Code::UnsupportedConstruct,
                cause: Some("not-yet-implemented".to_owned()),
                pointer: Some("/call/requirements".to_owned()),
                message: "value-validity-record-unresolved-holder: typed requirement references have no document-held identity".to_owned(),
            })?,
            filament_exact::Origin::new(
                filament_exact::Role::new("expression"),
                row.occurrence.ordinal,
            ),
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
/// # Errors
///
/// [`RunCause::UnknownRequirementClaim`] for an `items` entry whose claim
/// names no item of the call, before any item is negotiated; the analyze
/// settlement's refusal or fault otherwise.
#[implements("FR-1052-AC-10")]
#[implements("FR-621-AC-31")]
#[implements("FR-531-AC-69")]
pub(super) fn settle_call(
    checked: &fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    selection: &Requirements,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: AnalyzeLimits,
    settle: &Settle<'_>,
    certification: CertificationPolicy,
) -> Result<SettledRun> {
    let resolved = resolve_held_claims(
        checked,
        packages,
        (limits.emit, limits.read),
        members.temporal_selections(),
        selection,
    )?;
    let original = selection;
    let selection = resolved.as_ref();
    let items = match admitted_call_items(checked, members, packages, limits, selection, original)?
    {
        Some(admitted) => admitted.items,
        None => source_call_items(members, selection, original)?,
    };
    let package = checked.package();
    let mut registry = fsl_route::Registry::new();
    for descriptor in settle.engines.registrations() {
        registry
            .register(descriptor.clone())
            .map_err(|_| RunCause::AnalyzeFault)?;
    }
    let resolved = resolve_call_items(package, members.function(), &items, &registry);
    let mut provision =
        SourceProvision::default().with_temporal_selections(members.temporal_selections().to_vec());
    for source in std::iter::once(checked.source()).chain(checked.libraries()) {
        provision.insert(source.reference(), source.text().as_bytes().to_vec());
    }
    let documents = DocumentProvision::new();
    let subject = SubjectSelection::default_over(&documents);
    let run = AnalyzeRun {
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
    settle_run(run, settle.negotiate, settle.cancel).map_err(|error| match error {
        AnalyzeDocumentError::ReferenceOutput(error) => {
            super::analyze::reference_output_cause(error)
        }
        AnalyzeDocumentError::Refused(refusal) => RunCause::AnalyzeRefused(Box::new(refusal)),
        AnalyzeDocumentError::NativeConstruction(outcome) => {
            super::analyze::native_construction_cause(outcome)
        }
        AnalyzeDocumentError::Fault => RunCause::AnalyzeFault,
        AnalyzeDocumentError::Identity(error) => super::identity_cause(error),
        AnalyzeDocumentError::TemporalSmtOutcome(_) => RunCause::AnalyzeFault,
    })
}

/// The call's items selected from the strict read-back of `checked`'s own
/// emission, the same facts and the same selection the package route settles
/// over. `None` when the source package has no complete admitted read: an
/// emission that only its graph survives (FR-940-AC-61), a refusal the
/// settlement reports itself under the one allowance, or an unreadable
/// emission. The settlement then keeps the source items.
fn admitted_call_items(
    checked: &fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: AnalyzeLimits,
    selection: &Requirements,
    original: &Requirements,
) -> Result<Option<ValueCallItems>> {
    let package = checked.package();
    let Ok(identity) = fsl_semantics::library::LibraryName::new(package.graph().package_name())
    else {
        return Ok(None);
    };
    let fsl_package::AnalysisEmission::Complete(emission) =
        fsl_package::emit_checked_for_analysis(package, members.temporal_selections(), limits.emit)
    else {
        return Ok(None);
    };
    let Ok(read) = fsl_package::read_evaluation_emission(
        package,
        &emission,
        identity,
        packages,
        limits.read,
        limits.emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    ) else {
        return Ok(None);
    };
    let mut graph = fsl_analyze::analyze::DocumentGraphs::of_bytes(read.canonical_bytes())
        .map_err(|_| RunCause::AnalyzeFault)?;
    value_call_items(&read, &mut graph, members.function(), selection, original).map(Some)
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
    packages: &fsl_semantics::model::intake::PackageInput,
    (emit, read): (fsl_package::EmitLimits, fsl_package::V2ReadLimits),
    selections: &[fsl_package::TemporalClockSelection],
    selection: &'a Requirements,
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
        selections,
    )
    .map_err(|refusal| RunCause::AnalyzeRefused(Box::new(refusal)))?;
    resolve_held_claims_in(&graph, selection)
}

/// Resolve document-held selection claims against their admitted artifact's graph.
pub(super) fn resolve_held_claims_in<'a>(
    graph: &fsl_semantics::check::wire_id::WireGraph,
    selection: &'a Requirements,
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
            .structural_value(&entry.claim["node"])
            .map_err(|message| {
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
                    reason: message,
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
