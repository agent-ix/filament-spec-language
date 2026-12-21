// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: value-validity request facts read from admitted requirement rows.

use filament_checked::model::capability::Capability;
use filament_contract_model::{
    CapabilityKind, DomainKey as WireKey, DomainKind as WireKind, RequirementExtent,
    RequirementItemRow, RequirementRecord as WireRecord,
};
use filament_exact::{Bounds, Origin, Role, Stop, StorageBudget};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{BarePackage, ValueFunction};
use fsl_route::request::RequirementItem;
use fsl_route::Registry;
use fsl_semantics::check::PathGuard;
use fsl_semantics::family::ClaimExtent;
use ix_trace_rs::implements;

/// The `role` occurrence `ordinal` of `package`'s `node`, its key, role and
/// origin retained under `bounds` and `storage`; `None` when the package
/// holds no key for `node`.
fn occurrence_of(
    package: &BarePackage<'_>,
    node: &filament_contract_model::CheckedNodeId,
    role: &str,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<OccurrenceKey>, Stop> {
    let Some(key) = package.node_key(node, bounds, storage)? else {
        return Ok(None);
    };
    let role = Role::construct(role.to_owned(), bounds, storage)?;
    let origin = Origin::construct(role, ordinal, bounds, storage)?;
    Ok(Some(OccurrenceKey::new(key, origin)))
}

pub(crate) fn occurrence(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<OccurrenceKey>, Stop> {
    occurrence_of(
        package,
        &row.claim,
        "expression",
        row.occurrence.ordinal,
        bounds,
        storage,
    )
}

pub(super) fn extent(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ClaimExtent>, Stop> {
    let RequirementExtent::Unbounded(domains) = &row.extent else {
        return Ok(Some(ClaimExtent::Bounded));
    };
    let mut read = std::collections::BTreeMap::new();
    for (key, kind) in domains {
        let key = match key {
            WireKey::Node { node, path } => {
                let Some(node) = package.node_key(node, bounds, storage)? else {
                    return Ok(None);
                };
                DomainKey::Node {
                    node,
                    path: path.clone(),
                }
            }
            WireKey::Population {
                member_type,
                ordinal,
            } => {
                let Some(member_type) = package.node_key(member_type, bounds, storage)? else {
                    return Ok(None);
                };
                DomainKey::Population {
                    member_type,
                    ordinal: *ordinal,
                }
            }
        };
        let kind = match kind {
            WireKind::Collection => DomainKind::Collection,
            WireKind::Population => DomainKind::Population,
            WireKind::Integer => DomainKind::Integer,
            WireKind::Recursive => DomainKind::Recursive,
            WireKind::Quantity => DomainKind::Quantity,
            WireKind::Loop => DomainKind::Loop,
            WireKind::InfiniteTrace => DomainKind::InfiniteTrace,
        };
        read.insert(key, kind);
    }
    Ok(Some(ClaimExtent::from_domains(read)))
}

/// Read the admitted operation-contract record and its already-classified
/// extent. The route must use these checked facts instead of classifying the
/// source clause again.
#[implements("FR-940-AC-33")]
pub(crate) fn operation_contract_record<'row>(
    package: &BarePackage<'_>,
    row: &'row RequirementItemRow,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<
    Option<(
        &'row filament_contract_model::OperationContractRecord,
        ClaimExtent,
    )>,
    Stop,
> {
    if row.kind != CapabilityKind::OperationContract {
        return Ok(None);
    }
    let Some(WireRecord::OperationContract(record)) = row.record.as_ref() else {
        return Ok(None);
    };
    let held = std::iter::once(&record.result_bound)
        .chain(record.operation.as_ref())
        .chain(&record.model_objects)
        .chain(
            record
                .populations
                .iter()
                .map(|population| &population.member_type),
        );
    for node in held {
        if package.node_key(node, bounds, storage)?.is_none() {
            return Ok(None);
        }
    }
    Ok(extent(package, row, bounds, storage)?.map(|extent| (record, extent)))
}

/// Why an admitted row has no supported request-item read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PackageRequirementRefusal {
    UnsupportedKind(CapabilityKind),
    MissingFact(&'static str),
    /// Reading the row's identities stopped under the route's bounds.
    Stopped(Stop),
}

#[implements("FR-940-AC-13")]
pub(crate) fn requirement_item(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
    index: RequestIndex,
    registry: &Registry,
    named: Option<&BackendId>,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<RequirementItem, PackageRequirementRefusal> {
    if row.kind != CapabilityKind::ValueValidity {
        return Err(PackageRequirementRefusal::UnsupportedKind(row.kind));
    }
    item(package, row, index, registry, named, bounds, storage)
        .map_err(PackageRequirementRefusal::Stopped)?
        .ok_or(PackageRequirementRefusal::MissingFact(
            "value-validity-record",
        ))
}

#[implements("FR-940-AC-13")]
#[allow(clippy::too_many_arguments)]
fn item(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
    index: RequestIndex,
    registry: &Registry,
    named: Option<&BackendId>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<RequirementItem>, Stop> {
    if row.kind != CapabilityKind::ValueValidity {
        return Ok(None);
    }
    let Some(WireRecord::ValueValidity(record)) = row.record.as_ref() else {
        return Ok(None);
    };
    let expression =
        |node, ordinal| occurrence_of(package, node, "expression", ordinal, bounds, storage);
    let conversion = match &record.conversion {
        Some((node, ordinal)) => match expression(node, *ordinal)? {
            Some(conversion) => Some(conversion),
            None => return Ok(None),
        },
        None => None,
    };
    let mut guards = Vec::new();
    for guard in package.package().path_condition(record).iter() {
        let Some(at) = expression(guard.guard, guard.occurrence)? else {
            return Ok(None);
        };
        guards.push(PathGuard::new(at, guard.holds));
    }
    let Some(claim) = occurrence(package, row, bounds, storage)? else {
        return Ok(None);
    };
    let Some(extent) = extent(package, row, bounds, storage)? else {
        return Ok(None);
    };
    let Some(result_bound) = package.node_key(&record.result_bound, bounds, storage)? else {
        return Ok(None);
    };
    Ok(Some(RequirementItem::value_operation(
        index,
        claim,
        &extent,
        result_bound,
        conversion,
        guards,
        registry.candidates(Capability::ValueValidity, named),
    )))
}

/// What a function name denotes as a `value-validity` claim over an admitted
/// package (FSpec FR-484 "Claim"; FSL FR-940 "Claim names"). Analyze's
/// value-validity resolver and `native-generate/1` both read it; neither
/// holds a second copy of the occurrence selection or the `Boolean` test.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueClaim {
    /// A `Boolean` function: its body root at its least `claim` or
    /// `declaration` occurrence (the `clause` form), or the scalar-operation
    /// occurrence the caller selected.
    Clause {
        /// The function the name selected.
        function: ValueFunction,
        /// The claimed occurrence.
        claim: OccurrenceKey,
        /// The body root's semantic type, `None` for a self-typed node.
        semantic_type: Option<filament_exact::NodeKey>,
    },
    /// A function that is not a form: a non-`Boolean` function, claimed at
    /// its own `declaration` occurrence, which a linked engine declines.
    NotAForm {
        /// The function the name selected.
        function: ValueFunction,
        /// The function's `declaration` occurrence.
        claim: OccurrenceKey,
    },
    /// A `Boolean` function whose body carries no `claim` or `declaration`
    /// occurrence (a literal, a local, a protocol reference): nothing to claim.
    Pending {
        /// The function the name selected; its `declaration` occurrence is
        /// the locus the claim is reported at.
        function: ValueFunction,
    },
}

/// The one definition of what `name` denotes as a value-validity claim in
/// `view`. `selected` is a scalar-operation occurrence the caller already
/// holds (the call route); without it the function's clause is claimed.
/// `None` when no single pure function carries the name
/// (`AnalysisView::value_function`). The identities read are retained under
/// `bounds` and `storage`; a stop there is returned as the stop it is.
#[implements("FR-940-AC-71")]
pub fn package_value_claim(
    view: &BarePackage<'_>,
    name: &str,
    selected: Option<&OccurrenceKey>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ValueClaim>, Stop> {
    use fsl_package::AnalysisView;
    let Some(function) = view.value_function(name) else {
        return Ok(None);
    };
    let pending = || ValueClaim::Pending {
        function: function.clone(),
    };
    let boolean = view
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == function.node)
        .is_some_and(|node| {
            view.package().node_kind(&node.semantic_type)
                == Some(filament_contract_model::CheckedNodeKind::ScalarType(
                    filament_contract_model::ScalarTypeForm::Boolean,
                ))
        });
    if selected.is_none() && !boolean {
        return not_a_form(view, function, bounds, storage).map(Some);
    }
    let Some(body) = view.value_function_clause(&function, bounds, storage)? else {
        return Ok(Some(pending()));
    };
    let mut clauses: Vec<&OccurrenceKey> = body
        .occurrences
        .iter()
        .filter(|occurrence| matches!(occurrence.origin().role().as_str(), "claim" | "declaration"))
        .collect();
    clauses.sort();
    let Some(claim) = selected.or_else(|| clauses.first().copied()) else {
        return Ok(Some(pending()));
    };
    Ok(Some(ValueClaim::Clause {
        claim: claim.clone(),
        semantic_type: body.semantic_type,
        function,
    }))
}

/// The function's own `declaration` occurrence as a claim that is not a form,
/// its identities retained under `bounds` and `storage`.
pub fn not_a_form(
    view: &BarePackage<'_>,
    function: ValueFunction,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ValueClaim, Stop> {
    let declared = occurrence_of(
        view,
        &function.node,
        "declaration",
        function.declaration.ordinal,
        bounds,
        storage,
    )?;
    Ok(match declared {
        Some(claim) => ValueClaim::NotAForm { claim, function },
        None => ValueClaim::Pending { function },
    })
}

/// What reading a function claim's clause as an evaluable target yields: the
/// one place the "not a form" rule of FSpec FR-484 "Claim" is applied to a
/// selection, shared by analyze and generate.
pub enum ClauseTarget<'p> {
    /// The clause's target.
    Target(Box<fsl_replay::value_check::ValueTarget<'p>>),
    /// The claim selects no form: declined, never a refusal.
    NotAForm,
    /// The package's function does not project to an evaluator form, or its
    /// requirement holders are unresolved.
    Unread(fsl_replay::value_check::PackageSelection),
}

/// The target of the clause `claim` of `function`, or why it has none; the
/// selection is read under `bounds` and `storage`.
pub fn clause_target<'p>(
    view: &'p BarePackage<'p>,
    function: &ValueFunction,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> ClauseTarget<'p> {
    use fsl_replay::value_check::{PackageSelection, ValueCheckSelection, ValueTarget};
    match ValueTarget::select_package(view, function, claim, bounds, storage) {
        Ok(target) => ClauseTarget::Target(Box::new(target)),
        Err(PackageSelection::Selection(ValueCheckSelection::NoForm)) => ClauseTarget::NotAForm,
        Err(refusal) => ClauseTarget::Unread(refusal),
    }
}
