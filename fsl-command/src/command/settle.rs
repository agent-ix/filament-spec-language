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
/// The program is emitted and strictly read back once. When that read is
/// complete, the items are selected from, and run over, the admitted package
/// by the one package settlement the package route uses. The checked source
/// graph settles only a program with no complete read-back: an emission that
/// survives as its graph alone (FR-940-AC-61/66), whose source item stays
/// available, or a read the settlement itself must report under its own
/// allowance.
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
    packages: &fsl_semantics::model::intake::PackageInput,
    catalog: Option<&fsl_semantics::library::bundle::DefinitionCatalog>,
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
    if let (Some(catalog), Some(read)) =
        (catalog, admitted_read(checked, members, packages, limits))
    {
        return settle_admitted_call(
            AdmittedCall {
                checked,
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
    )
}

/// The one strict read-back of `checked`'s own emission, or `None` when the
/// package has none: an emission only its graph survives (FR-940-AC-61), a
/// refusal the source settlement reports itself, or an unreadable emission.
fn admitted_read<'p>(
    checked: &'p fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: AnalyzeLimits,
) -> Option<fsl_package::AdmittedPackageRead<'p>> {
    let package = checked.package();
    let identity = fsl_semantics::library::LibraryName::new(package.graph().package_name()).ok()?;
    let fsl_package::AnalysisEmission::Complete(emission) =
        fsl_package::emit_checked_for_analysis(package, members.temporal_selections(), limits.emit)
    else {
        return None;
    };
    fsl_package::read_evaluation_emission(
        package,
        &emission,
        identity,
        packages,
        limits.read,
        limits.emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .ok()
}

/// What settling a call over its admitted read-back reads.
struct AdmittedCall<'a> {
    checked: &'a fsl_replay::spine::CheckedUnit,
    members: &'a fsl_replay::CallRequirements,
    read: &'a fsl_package::AdmittedPackageRead<'a>,
    packages: &'a fsl_semantics::model::intake::PackageInput,
    catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
    limits: AnalyzeLimits,
    certification: CertificationPolicy,
}

/// Select the call's items from the admitted read-back and settle them
/// through the package settlement, over the admitted package, the identity
/// and equality rows its own emission produced, and each library's own
/// admitted artifact with that library's own witnesses.
///
/// # Errors
///
/// As [`settle_call`].
fn settle_admitted_call(
    call: AdmittedCall<'_>,
    selection: &Requirements,
    original: &Requirements,
    settle: &Settle<'_>,
) -> Result<SettledRun> {
    use fsl_analyze::analyze::document::{PackageRun, PackageRunError};
    use fsl_package::{BarePackage, BareSupply, DependencyArtifact};

    let AdmittedCall {
        checked,
        members,
        read,
        packages,
        catalog,
        limits,
        certification,
    } = call;
    let mut graph = fsl_analyze::analyze::DocumentGraphs::of_bytes(read.canonical_bytes())
        .map_err(|_| RunCause::AnalyzeFault)?;
    let ValueCallItems { items, selections } =
        value_call_items(read, &mut graph, members.function(), selection, original)?;
    refuse_disagreeing_items(members, &items)?;
    let root = checked.package();
    let admitted = read.admitted();
    let mut budget = limits.read.native_join_budget();
    let witnesses = |emission: &fsl_package::Emission,
                     package: &filament_contract_model::CheckedPackageV2,
                     budget: &mut filament_contract_model::NativeJoinBudget| {
        let identities = emission
            .identity_rows(package, budget)
            .map_err(|_| RunCause::AnalyzeFault)?;
        let equality = emission
            .equality_witness(package, budget)
            .map_err(|_| RunCause::AnalyzeFault)?;
        Ok::<_, RunCause>((identities, equality))
    };
    let mut dependencies = Vec::new();
    for selected in root.dependency_selections().keys() {
        let (Some(emission), Some(package)) = (
            root.dependency_emission(selected),
            read.admitted_packages().shared_package(selected),
        ) else {
            return Err(RunCause::AnalyzeFault);
        };
        let (identities, equality) = witnesses(emission, &package, &mut budget)?;
        let identity_bytes: std::sync::Arc<[u8]> = identities
            .to_bytes(&package)
            .map_err(|_| RunCause::AnalyzeFault)?
            .into();
        let equality_bytes: std::sync::Arc<[u8]> = equality
            .to_bytes(&package)
            .map_err(|_| RunCause::AnalyzeFault)?
            .into();
        dependencies.push(DependencyArtifact {
            identity: selected.to_string(),
            package,
            bytes: emission.package().bytes().into(),
            identity_bytes,
            equality_bytes,
            identities,
            equality,
        });
    }
    let (identities, equality) = witnesses(read.emission(), admitted, &mut budget)?;
    let bare = BarePackage::new(admitted)
        .with_dependency_artifacts(&dependencies, &mut budget)
        .and_then(|package| {
            package
                .with_supply(
                    BareSupply {
                        identities: &identities,
                        equality: Some(&equality),
                    },
                    &mut budget,
                )
                .map_err(fsl_package::DependencyJoinRefusal::from)
        })
        .map_err(super::analyze::dependency_join_cause)?;
    let identity_bytes = identities
        .to_bytes(bare.package())
        .map_err(|_| RunCause::AnalyzeFault)?;
    let documents = DocumentProvision::new();
    let subject = SubjectSelection::default_over(&documents);
    fsl_analyze::analyze::document::settle_package_call(
        PackageRun {
            package: &bare,
            package_bytes: read.canonical_bytes(),
            supply: fsl_replay::HandoffSupply {
                dependencies: &dependencies,
                identities: &identity_bytes,
                equality: None,
                definition_catalog: catalog,
            },
            binding: subject.binding(packages, &documents),
            subject,
            items: Some(&selections),
            engines: settle.engines,
            limits,
            budget,
            certification,
            invocation: None,
        },
        members.function(),
        &items,
        settle.negotiate,
        settle.cancel,
    )
    .map_err(|error: PackageRunError| package_settlement_cause(error))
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
        other => RunCause::ClauseRequest {
            member: "call.requirements".to_owned(),
            reason: other.to_string(),
        },
    }
}

fn document_cause(error: AnalyzeDocumentError) -> RunCause {
    match error {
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
    }
}

/// The admitted items and the checked source graph's association describe
/// one call: the same occurrence at the same FR-395 request index, in the same
/// order. A disagreement is a fault, never a re-indexed item.
fn refuse_disagreeing_items(
    members: &fsl_replay::CallRequirements,
    items: &[CallItem],
) -> Result<()> {
    if same_items(
        members
            .members()
            .iter()
            .map(|member| (member.occurrence(), member.request_index())),
        items,
    ) {
        Ok(())
    } else {
        Err(RunCause::AnalyzeFault)
    }
}

fn same_items<'a>(
    source: impl ExactSizeIterator<
        Item = (
            &'a filament_semantic_value::provenance::OccurrenceKey,
            fsl_foundation::RequestIndex,
        ),
    >,
    admitted: &[CallItem],
) -> bool {
    source.len() == admitted.len()
        && source
            .zip(admitted)
            .all(|((claim, index), item)| *claim == item.claim && index == item.request_index)
}

/// A program with no complete admitted read-back keeps the checked source
/// graph's items and settlement (FR-940-AC-61/66).
#[allow(clippy::too_many_arguments)]
fn settle_source_call(
    checked: &fsl_replay::spine::CheckedUnit,
    members: &fsl_replay::CallRequirements,
    selection: &Requirements,
    original: &Requirements,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: AnalyzeLimits,
    settle: &Settle<'_>,
    certification: CertificationPolicy,
) -> Result<SettledRun> {
    let items = source_call_items(members, selection, original)?;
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
    settle_run(run, settle.negotiate, settle.cancel).map_err(document_cause)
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

#[cfg(test)]
mod tests {
    use super::{same_items, CallItem};
    use filament_exact::{NodeKey, Origin, PathSegment, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::RequestIndex;
    use ix_trace_rs::trace;

    fn occurrence(ordinal: u64) -> OccurrenceKey {
        let node = NodeKey::new("test", vec![PathSegment::Text("f".to_owned())], 0).expect("node");
        OccurrenceKey::new(node, Origin::new(Role::new("expression"), ordinal))
    }

    fn item(ordinal: u64, index: usize) -> CallItem {
        CallItem {
            claim: occurrence(ordinal),
            request_index: RequestIndex::new(index),
            backend: None,
            options: std::collections::BTreeMap::new(),
        }
    }

    /// FR-621-AC-31: the admitted and source associations of one call agree
    /// on each occurrence, its request index and the order, or they are not
    /// the same call.
    #[trace("FR-621-AC-31")]
    #[test]
    fn admitted_and_source_items_agree_only_on_occurrence_index_and_order() {
        let first = occurrence(1);
        let second = occurrence(2);
        let admitted = [item(1, 0), item(2, 3)];
        let source = |pairs: Vec<(&OccurrenceKey, usize)>| {
            same_items(
                pairs
                    .into_iter()
                    .map(|(claim, index)| (claim, RequestIndex::new(index))),
                &admitted,
            )
        };
        assert!(source(vec![(&first, 0), (&second, 3)]));
        assert!(!source(vec![(&first, 0), (&second, 2)]), "another index");
        assert!(!source(vec![(&second, 3), (&first, 0)]), "another order");
        assert!(!source(vec![(&first, 0)]), "a missing item");
    }
}
