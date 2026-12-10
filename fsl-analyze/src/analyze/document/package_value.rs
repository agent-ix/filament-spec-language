// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: value-validity request facts read from admitted requirement rows.

use filament_checked::model::capability::Capability;
use filament_contract_model::{
    CapabilityKind, DomainKey as WireKey, DomainKind as WireKind, RequirementExtent,
    RequirementItemRow, RequirementRecord as WireRecord,
};
use filament_exact::{Origin, Role};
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

pub(crate) fn occurrence(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
) -> Option<OccurrenceKey> {
    Some(OccurrenceKey::new(
        package.node_key(&row.claim)?,
        Origin::new(Role::new("expression"), row.occurrence.ordinal),
    ))
}

pub(super) fn extent(package: &BarePackage<'_>, row: &RequirementItemRow) -> Option<ClaimExtent> {
    let RequirementExtent::Unbounded(domains) = &row.extent else {
        return Some(ClaimExtent::Bounded);
    };
    let domains = domains
        .iter()
        .map(|(key, kind)| {
            let key = match key {
                WireKey::Node { node, path } => DomainKey::Node {
                    node: package.node_key(node)?,
                    path: path.clone(),
                },
                WireKey::Population {
                    member_type,
                    ordinal,
                } => DomainKey::Population {
                    member_type: package.node_key(member_type)?,
                    ordinal: *ordinal,
                },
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
            Some((key, kind))
        })
        .collect::<Option<std::collections::BTreeMap<_, _>>>()?;
    Some(ClaimExtent::from_domains(domains))
}

/// Read the admitted operation-contract record and its already-classified
/// extent. The route must use these checked facts instead of classifying the
/// source clause again.
#[implements("FR-940-AC-33")]
pub(crate) fn operation_contract_record<'row>(
    package: &BarePackage<'_>,
    row: &'row RequirementItemRow,
) -> Option<(
    &'row filament_contract_model::OperationContractRecord,
    ClaimExtent,
)> {
    if row.kind != CapabilityKind::OperationContract {
        return None;
    }
    let Some(WireRecord::OperationContract(record)) = row.record.as_ref() else {
        return None;
    };
    package.node_key(&record.result_bound)?;
    if let Some(operation) = &record.operation {
        package.node_key(operation)?;
    }
    for object in &record.model_objects {
        package.node_key(object)?;
    }
    for population in &record.populations {
        package.node_key(&population.member_type)?;
    }
    Some((record, extent(package, row)?))
}

/// Why an admitted row has no supported request-item read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PackageRequirementRefusal {
    UnsupportedKind(CapabilityKind),
    MissingFact(&'static str),
}

#[implements("FR-940-AC-13")]
pub(crate) fn requirement_item(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
    index: RequestIndex,
    registry: &Registry,
    named: Option<&BackendId>,
) -> Result<RequirementItem, PackageRequirementRefusal> {
    if row.kind != CapabilityKind::ValueValidity {
        return Err(PackageRequirementRefusal::UnsupportedKind(row.kind));
    }
    item(package, row, index, registry, named).ok_or(PackageRequirementRefusal::MissingFact(
        "value-validity-record",
    ))
}

#[implements("FR-940-AC-13")]
fn item(
    package: &BarePackage<'_>,
    row: &RequirementItemRow,
    index: RequestIndex,
    registry: &Registry,
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    if row.kind != CapabilityKind::ValueValidity {
        return None;
    }
    let Some(WireRecord::ValueValidity(record)) = row.record.as_ref() else {
        return None;
    };
    let expression = |node, ordinal| {
        Some(OccurrenceKey::new(
            package.node_key(node)?,
            Origin::new(Role::new("expression"), ordinal),
        ))
    };
    let conversion = match &record.conversion {
        Some((node, ordinal)) => Some(expression(node, *ordinal)?),
        None => None,
    };
    let guards = package
        .package()
        .path_condition(record)
        .iter()
        .map(|guard| {
            Some(PathGuard::new(
                expression(guard.guard, guard.occurrence)?,
                guard.holds,
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(RequirementItem::value_operation(
        index,
        occurrence(package, row)?,
        &extent(package, row)?,
        package.node_key(&record.result_bound)?,
        conversion,
        guards,
        registry.candidates(Capability::ValueValidity, named),
    ))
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
/// (`AnalysisView::value_function`).
#[implements("FR-940-AC-71")]
pub fn package_value_claim(
    view: &BarePackage<'_>,
    name: &str,
    selected: Option<&OccurrenceKey>,
) -> Option<ValueClaim> {
    use fsl_package::AnalysisView;
    let function = view.value_function(name)?;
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
        return Some(not_a_form(view, function));
    }
    let Some(body) = view.value_function_clause(&function) else {
        return Some(pending());
    };
    let mut clauses: Vec<&OccurrenceKey> = body
        .occurrences
        .iter()
        .filter(|occurrence| matches!(occurrence.origin().role().as_str(), "claim" | "declaration"))
        .collect();
    clauses.sort();
    let Some(claim) = selected.or_else(|| clauses.first().copied()) else {
        return Some(pending());
    };
    Some(ValueClaim::Clause {
        claim: claim.clone(),
        semantic_type: body.semantic_type,
        function,
    })
}

/// The function's own `declaration` occurrence as a claim that is not a form.
pub fn not_a_form(view: &BarePackage<'_>, function: ValueFunction) -> ValueClaim {
    match view.node_key(&function.node) {
        Some(node) => ValueClaim::NotAForm {
            claim: OccurrenceKey::new(
                node,
                Origin::new(Role::new("declaration"), function.declaration.ordinal),
            ),
            function,
        },
        None => ValueClaim::Pending { function },
    }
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

/// The target of the clause `claim` of `function`, or why it has none.
pub fn clause_target<'p>(
    view: &'p BarePackage<'p>,
    function: &ValueFunction,
    claim: &OccurrenceKey,
) -> ClauseTarget<'p> {
    use fsl_replay::value_check::{PackageSelection, ValueCheckSelection, ValueTarget};
    match ValueTarget::select_package(view, function, claim) {
        Ok(target) => ClauseTarget::Target(Box::new(target)),
        Err(PackageSelection::Selection(ValueCheckSelection::NoForm)) => ClauseTarget::NotAForm,
        Err(refusal) => ClauseTarget::Unread(refusal),
    }
}
