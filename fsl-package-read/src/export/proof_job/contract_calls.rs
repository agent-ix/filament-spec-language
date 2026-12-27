// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original caller and exact callee proofs of one Kani invocation.

use filament_contract_model::{
    CheckedNodeId, CheckedOccurrence, CheckedOccurrenceRole, CheckedSourceRef, CheckedTerm,
};
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

use super::{scope, PreparedProof, ProofJob, ProofSelectionRefusal as Refusal, Target};

/// Name the Rust helper emitted for a checked function declaration.
pub fn function_helper_name(name: &str, ordinal: u64) -> String {
    let suffix = name
        .chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() || character == '_' {
                character
            } else {
                '_'
            }
        })
        .collect::<String>();
    format!("__fsl_function_{suffix}_{ordinal}")
}

/// One exact call occurrence that uses the generated contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ContractCallSite<'a> {
    /// Checked application node reached by the caller.
    pub node: &'a CheckedNodeId,
    /// Its original occurrence in the selected caller.
    pub occurrence: &'a CheckedOccurrence,
}

/// A property that the caller emits at an abstracted call site.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContractSiteProperty {
    /// The joint call inputs are admitted by the callee proof.
    CallerDomain,
    /// Every original checked callee precondition holds before substitution.
    CalleePreconditions,
    /// An admitted input reaches the checked call.
    Reachability,
}

/// The referenced generated contract, including the bytes shared by both harnesses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ContractArtifact<'a> {
    /// Identity of the emitted artifact in the current proof input.
    pub path: &'a str,
    /// Exact bytes produced for the checked callee contract.
    pub bytes: &'a [u8],
}

/// Candidate use of one exact checked contract by one caller member.
#[derive(Debug)]
pub struct ContractProofSelection<'a> {
    /// Position of the original caller member in its prepared proof.
    pub caller_position: usize,
    /// Original call sites covered by the callee's joint domain.
    pub sites: &'a [ContractCallSite<'a>],
    /// Exact checked callee contract occurrence.
    pub callee: &'a PreparedProof<'a>,
    /// Caller executable harness.
    pub caller_harness: &'a str,
    /// Executable harness that discharges the callee contract.
    pub proof_harness: &'a str,
    /// Generated contract shared by both harnesses.
    pub contract: ContractArtifact<'a>,
}

/// The checked callee proof of an abstracted call in the original proof census.
#[derive(Debug)]
pub struct ContractProof<'a> {
    selected: ContractProofSelection<'a>,
    declaration: &'a CheckedNodeId,
    qualified_name: &'a [Box<str>],
    parameters: &'a [CheckedTerm],
    result: &'a CheckedNodeId,
}

impl<'a> ContractProof<'a> {
    /// Read the original caller position.
    pub const fn caller_position(&self) -> usize {
        self.selected.caller_position
    }

    /// The checked sites whose joint domain and preconditions must be established.
    pub const fn call_sites(&self) -> &'a [ContractCallSite<'a>] {
        self.selected.sites
    }

    /// Name a property in the original ordered call census for both emission and report binding.
    pub fn property_label(
        &self,
        site: ContractCallSite<'_>,
        property: ContractSiteProperty,
    ) -> Option<String> {
        let position = self
            .call_sites()
            .iter()
            .position(|site_| site_.node == site.node && site_.occurrence == site.occurrence)?;
        let property = match property {
            ContractSiteProperty::CallerDomain => "callee domain covers caller inputs",
            ContractSiteProperty::CalleePreconditions => "callee preconditions hold at the call",
            ContractSiteProperty::Reachability => "admitted execution reaches the call",
        };
        let name = self.qualified_name().join("::");
        let name = name
            .bytes()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        Some(format!(
            "{property}; caller member {}, callee {name}, call site {position}",
            self.caller_position()
        ))
    }

    /// Borrow the original callee contract occurrence and its type authority.
    pub fn callee(&self) -> ProofJob<'a> {
        self.selected.callee.job()
    }

    /// Borrow the callee's original parameter binders in declaration order.
    pub const fn parameters(&self) -> &'a [CheckedTerm] {
        self.parameters
    }

    /// Borrow the original semantic result type.
    pub const fn result_type(&self) -> &'a CheckedNodeId {
        self.result
    }

    /// The emitted caller harness that uses this contract.
    pub const fn caller_harness(&self) -> &'a str {
        self.selected.caller_harness
    }

    /// The emitted proof harness that discharges this contract.
    pub const fn proof_harness(&self) -> &'a str {
        self.selected.proof_harness
    }

    /// The exact generated artifact associated with both harnesses.
    pub const fn contract(&self) -> ContractArtifact<'a> {
        self.selected.contract
    }

    /// Borrow the original declaration for the implementation target resolver.
    pub const fn declaration(&self) -> &'a CheckedNodeId {
        self.declaration
    }

    /// Borrow the exact qualified source name of that declaration.
    pub const fn qualified_name(&self) -> &'a [Box<str>] {
        self.qualified_name
    }
}

impl<'a> PreparedProof<'a> {
    /// Admit the entire ordered set of callee proofs on the original caller.
    /// A caller retained here still owes all runtime goals and reports.
    #[implements("FSpec-FR-196-AC-12")]
    pub fn with_contract_proofs(
        mut self,
        selected: Vec<ContractProofSelection<'a>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Refusal> {
        if !self.contracts.is_empty() {
            return Err(Refusal::ContractInvocation);
        }
        let mut held = storage.reserve(0).map_err(Refusal::Stopped)?;
        let mut accepted = Vec::new();
        scope::reserve(&mut accepted, selected.len(), &mut held)?;
        for row in selected {
            bounds.poll().map_err(Refusal::Stopped)?;
            let checked = check(&self, row, bounds, storage)?;
            for original in &accepted {
                let original: &ContractProof<'_> = original;
                if original.proof_harness() == checked.proof_harness()
                    || (original.caller_position() == checked.caller_position()
                        && original.call_sites().iter().any(|left| {
                            checked.call_sites().iter().any(|right| {
                                left.node == right.node && left.occurrence == right.occurrence
                            })
                        }))
                {
                    return Err(Refusal::ContractInvocation);
                }
            }
            accepted.push(checked);
        }
        self.contracts = accepted;
        self._contract_storage = Some(held);
        Ok(self)
    }
}

fn check<'a>(
    caller: &PreparedProof<'a>,
    selected: ContractProofSelection<'a>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ContractProof<'a>, Refusal> {
    let invalid = Refusal::ContractInvocation;
    if !std::ptr::eq(caller.package, selected.callee.package)
        || selected.sites.is_empty()
        || selected.caller_position >= caller.job().base_member_count()
        || selected.caller_harness.is_empty()
        || selected.proof_harness.is_empty()
        || selected.caller_harness == selected.proof_harness
        || selected.contract.path.is_empty()
        || selected.contract.bytes.is_empty()
        || !selected.callee.contracts.is_empty()
    {
        return Err(invalid);
    }
    let Target::Value {
        declaration,
        record: None,
    } = &selected.callee.target
    else {
        return Err(invalid);
    };
    let qualified_name = super::read_node(caller.package, declaration, bounds)?
        .and_then(|node| node.declaration.as_ref())
        .ok_or(Refusal::ContractInvocation)?
        .qualified_name
        .as_slice();
    let (parameters, result) = caller
        .package
        .term(declaration)
        .and_then(crate::reader_protocol_projection::function_parts)
        .ok_or(Refusal::ContractInvocation)?;
    let CheckedTerm::Reference { target: result } = result else {
        return Err(Refusal::ContractInvocation);
    };
    if selected.callee.node != result || selected.callee.row.is_some() {
        return Err(Refusal::ContractInvocation);
    }
    let result = &super::read_node(caller.package, result, bounds)?
        .ok_or(Refusal::ContractInvocation)?
        .semantic_type;
    for (position, site) in selected.sites.iter().enumerate() {
        bounds.poll().map_err(Refusal::Stopped)?;
        let node = super::read_node(caller.package, site.node, bounds)?
            .ok_or(Refusal::ContractInvocation)?;
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = &node.body
        else {
            return Err(Refusal::ContractInvocation);
        };
        if operation.identity() != Some("filament.op.function.call")
            || !matches!(arguments.first(), Some(CheckedTerm::Reference { target }) if target == *declaration)
            || arguments.len().checked_sub(1) != Some(parameters.len())
            || &node.semantic_type != result
            || !node.occurrences.contains(site.occurrence)
            || selected.sites[..position]
                .iter()
                .any(|prior| prior.node == site.node && prior.occurrence == site.occurrence)
            || owned_occurrence(caller, site, bounds)?.is_none()
        {
            return Err(Refusal::ContractInvocation);
        }
    }
    check_call_census(caller, declaration, selected.sites, bounds, storage)?;
    Ok(ContractProof {
        selected,
        declaration,
        qualified_name,
        parameters,
        result,
    })
}

fn owned_occurrence<'p>(
    caller: &PreparedProof<'p>,
    site: &ContractCallSite<'_>,
    bounds: &Bounds,
) -> Result<Option<(&'p CheckedSourceRef, u64, u64)>, Refusal> {
    let mut calling_region = None;
    let mut site_region = None;
    for row in caller.package.source_map() {
        bounds.poll().map_err(Refusal::Stopped)?;
        if &row.node_id == caller.node
            && row.role.as_wire() == caller.occurrence.origin().role().as_str()
            && row.ordinal == caller.occurrence.origin().ordinal()
        {
            if calling_region.replace(&row.regions).is_some() {
                return Err(Refusal::ContractInvocation);
            }
        }
        if &row.node_id == site.node
            && row.role == site.occurrence.role
            && row.ordinal == site.occurrence.ordinal
        {
            if site_region.replace(&row.regions).is_some() {
                return Err(Refusal::ContractInvocation);
            }
        }
    }
    let (Some(calling_region), Some(site_region)) = (calling_region, site_region) else {
        return Ok(None);
    };
    let mut position = None;
    for site in site_region {
        bounds.poll().map_err(Refusal::Stopped)?;
        for caller in calling_region {
            bounds.poll().map_err(Refusal::Stopped)?;
            if caller.source == site.source && caller.start <= site.start && site.end <= caller.end
            {
                let candidate = (&site.source, site.start, site.end);
                if position.is_none_or(|previous| candidate < previous) {
                    position = Some(candidate);
                }
            }
        }
    }
    Ok(position)
}

fn check_call_census(
    caller: &PreparedProof<'_>,
    callee: &CheckedNodeId,
    selected: &[ContractCallSite<'_>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Refusal> {
    let package = caller.package;
    let mut held = storage.reserve(0).map_err(Refusal::Stopped)?;
    let mut pending = Vec::new();
    let mut seen = Vec::new();
    scope::reserve(&mut pending, 1, &mut held)?;
    pending.push((
        Some(caller.node),
        package
            .term(caller.node)
            .ok_or(Refusal::ContractInvocation)?,
    ));
    let mut found = Vec::new();
    scope::reserve(&mut found, selected.len(), &mut held)?;
    while let Some((id, term)) = pending.pop() {
        bounds.poll().map_err(Refusal::Stopped)?;
        if let Some(id) = id {
            if seen.contains(&id) {
                continue;
            }
            scope::reserve(&mut seen, 1, &mut held)?;
            seen.push(id);
        }
        scope::reserve(&mut pending, 1, &mut held)?;
        match term {
            CheckedTerm::Reference { target } => {
                if let Some(next) = package.term(target) {
                    pending.push((Some(target), next));
                }
            }
            CheckedTerm::Binding { value, .. } => pending.push((None, value)),
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                // A candidate must belong to the caller's own expressions.
                // References to called declarations do not enter their bodies.
                let arguments = if operation.identity() == Some("filament.op.function.call") {
                    if matches!(arguments.first(), Some(CheckedTerm::Reference { target }) if target == callee)
                    {
                        let id = id.ok_or(Refusal::ContractInvocation)?;
                        let node = super::read_node(package, id, bounds)?
                            .ok_or(Refusal::ContractInvocation)?;
                        for occurrence in node.occurrences.iter().filter(|occurrence| {
                            occurrence.role == CheckedOccurrenceRole::Expression
                        }) {
                            let site = ContractCallSite {
                                node: id,
                                occurrence,
                            };
                            if let Some(position) = owned_occurrence(caller, &site, bounds)? {
                                if found.len() == selected.len() {
                                    return Err(Refusal::ContractInvocation);
                                }
                                found.push((position, site));
                            }
                        }
                    }
                    arguments.get(1..).ok_or(Refusal::ContractInvocation)?
                } else {
                    arguments.as_slice()
                };
                scope::reserve(&mut pending, arguments.len(), &mut held)?;
                pending.extend(arguments.iter().rev().map(|term| (None, term)));
            }
            CheckedTerm::Aggregate { members, .. } => {
                scope::reserve(&mut pending, members.len(), &mut held)?;
                pending.extend(members.iter().rev().map(|term| (None, term)));
            }
            _ => {}
        }
    }
    found.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    if !found.windows(2).any(|pair| pair[0].0 == pair[1].0)
        && found
            .iter()
            .map(|(_, site)| (site.node, site.occurrence))
            .eq(selected.iter().map(|site| (site.node, site.occurrence)))
    {
        Ok(())
    } else {
        Err(Refusal::ContractInvocation)
    }
}
