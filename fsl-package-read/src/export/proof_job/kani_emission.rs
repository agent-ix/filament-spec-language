//! Match exact rendered statements against one admitted source artifact.

use std::sync::Arc;

use filament_exact::{Bounds, StorageBudget, StorageLease};
use ix_trace_rs::implements;

use super::{
    scope, ContractCallSite, ContractProof, ContractSiteProperty, ProofSelectionRefusal as Refusal,
};

/// The checked role of an emitted Kani statement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LinkedPropertyRole<'a> {
    /// An assertion of the original member's goal.
    Goal,
    /// A cover of the original member's admitted population.
    Cover,
    /// The caller's inputs belong to the callee's checked proof domain.
    CallerDomain(ContractCallSite<'a>),
    /// The callee's original preconditions hold at this call.
    CalleePreconditions(ContractCallSite<'a>),
    /// An admitted execution reaches this call.
    CallReachability(ContractCallSite<'a>),
}

impl<'a> LinkedPropertyRole<'a> {
    /// Whether the reported property must be a cover.
    pub const fn is_cover(self) -> bool {
        matches!(self, Self::Cover | Self::CallReachability(_))
    }

    /// The checked call occurrence and its required assertion or cover.
    pub const fn contract_site(self) -> Option<(ContractCallSite<'a>, ContractSiteProperty)> {
        use ContractSiteProperty as Site;
        match self {
            Self::CallerDomain(site) => Some((site, Site::CallerDomain)),
            Self::CalleePreconditions(site) => Some((site, Site::CalleePreconditions)),
            Self::CallReachability(site) => Some((site, Site::Reachability)),
            Self::Goal | Self::Cover => None,
        }
    }
}

/// A renderer-issued property, retaining the entire rendered condition and message.
#[derive(Clone, Copy, Debug)]
pub struct EmittedKaniProperty<'a> {
    /// The checked role of this statement.
    pub role: LinkedPropertyRole<'a>,
    /// The complete rendered Rust macro statement including its semicolon.
    pub statement: &'a str,
}

/// The exact rendered Kani selection and original property records.
#[derive(Clone, Copy, Debug)]
pub struct EmittedKaniProperties<'a> {
    /// The exact rendered harness symbol.
    pub selector: &'a str,
    /// Renderer-issued goals, covers and original call site checks.
    pub properties: &'a [EmittedKaniProperty<'a>],
}

/// The exact property sites the package reader resolved in the emitted artifact.
#[derive(Debug)]
pub struct AdmittedKaniProperties<'a> {
    selector: &'a str,
    properties: &'a [EmittedKaniProperty<'a>],
    sites: Vec<(u32, LinkedPropertyRole<'a>)>,
    _storage: StorageLease,
}

impl<'a> AdmittedKaniProperties<'a> {
    /// The authorized harness selection.
    pub const fn selector(&self) -> &'a str {
        self.selector
    }

    /// The one-based lines attributed to the original renderer statements.
    pub fn sites(&self) -> &[(u32, LinkedPropertyRole<'a>)] {
        &self.sites
    }

    /// Compare the retained member goal and population cover with their original renderer output.
    pub fn matches_member_statements(&self, goal: &str, cover: &str) -> bool {
        let goals = self.properties.iter().filter_map(|property| {
            matches!(property.role, LinkedPropertyRole::Goal).then_some(property.statement.trim())
        });
        let covers = self.properties.iter().filter_map(|property| {
            matches!(property.role, LinkedPropertyRole::Cover).then_some(property.statement.trim())
        });
        goals.eq([goal.trim()]) && covers.eq([cover.trim()])
    }

    /// Compare a retained call site statement with its sealed renderer output.
    pub fn matches_property(&self, emitted: EmittedKaniProperty<'_>) -> bool {
        self.properties.iter().any(|property| {
            property.role == emitted.role && property.statement.trim() == emitted.statement.trim()
        })
    }

    #[implements("FSpec-FR-196-AC-12", "FSpec-FR-331-AC-91")]
    pub(super) fn admit(
        source: &str,
        emitted: EmittedKaniProperties<'a>,
        contracts: &[ContractProof<'a>],
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Arc<Self>, Refusal> {
        let invalid = || Refusal::EmittedScope;
        let mut expected = contracts
            .iter()
            .filter(|contract| contract.caller_position() == position)
            .flat_map(|contract| {
                contract.call_sites().iter().flat_map(move |&site| {
                    [
                        (contract, site, ContractSiteProperty::CallerDomain),
                        (contract, site, ContractSiteProperty::CalleePreconditions),
                        (contract, site, ContractSiteProperty::Reachability),
                    ]
                })
            });
        if emitted.selector.is_empty() {
            return Err(invalid());
        }
        let bytes = std::mem::size_of::<Self>() + 2 * std::mem::size_of::<usize>();
        let mut held = storage
            .reserve(filament_exact::length_amount(bytes))
            .map_err(Refusal::Stopped)?;
        let mut sites = Vec::new();
        scope::reserve(&mut sites, emitted.properties.len(), &mut held)?;
        let mut goal = false;
        let mut cover = false;
        for property in emitted.properties {
            let statement = property.statement.trim();
            let prefix = if property.role.is_cover() {
                "kani::cover!("
            } else {
                "assert!("
            };
            if !statement.starts_with(prefix) || !statement.ends_with(");") {
                return Err(invalid());
            }
            match property.role {
                LinkedPropertyRole::Goal => goal = true,
                LinkedPropertyRole::Cover => cover = true,
                role => {
                    let (contract, site, kind) = expected.next().ok_or_else(invalid)?;
                    let (original, actual_kind) = role.contract_site().ok_or_else(invalid)?;
                    if kind != actual_kind
                        || site.node != original.node
                        || site.occurrence != original.occurrence
                        || !exact_label(
                            statement,
                            &contract.property_label(site, kind).ok_or_else(invalid)?,
                        )
                    {
                        return Err(invalid());
                    }
                }
            }
            let line = exact_statement_line(source, statement, bounds)?;
            if sites.iter().any(|(prior, _)| *prior == line) {
                return Err(invalid());
            }
            sites.push((line, property.role));
        }
        if !goal || !cover || expected.next().is_some() {
            return Err(invalid());
        }
        Ok(Arc::new(Self {
            selector: emitted.selector,
            properties: emitted.properties,
            sites,
            _storage: held,
        }))
    }
}

fn exact_label(statement: &str, expected: &str) -> bool {
    statement
        .strip_suffix("\");")
        .and_then(|line| line.rsplit_once(", \""))
        .is_some_and(|(_, label)| label == expected)
}

fn exact_statement_line(source: &str, statement: &str, bounds: &Bounds) -> Result<u32, Refusal> {
    let mut found = None;
    for (index, row) in source.lines().enumerate() {
        bounds.poll().map_err(Refusal::Stopped)?;
        if row.trim() == statement {
            let line = u32::try_from(index)
                .ok()
                .and_then(|index| index.checked_add(1))
                .ok_or(Refusal::EmittedScope)?;
            if found.replace(line).is_some() {
                return Err(Refusal::EmittedScope);
            }
        }
    }
    found.ok_or(Refusal::EmittedScope)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-91")]
    fn proof_statement_rejects_changed_condition_with_the_original_label() {
        let bounds = crate::term_scan::deep::limits().0;
        let goal = "assert!(checked_condition, \"checked goal\");";
        assert_eq!(exact_statement_line(goal, goal, &bounds).unwrap(), 1);
        assert!(exact_statement_line(
            "assert!(unrelated_condition, \"checked goal\");",
            goal,
            &bounds
        )
        .is_err());
    }
}
