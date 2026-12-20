// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283: caller text at an original checked atom's exact source span.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{Source, Span};
use ix_trace_rs::implements;

use fsl_replay_spine::spine::call::RunRefusal;

use fsl_replay_spine::spine::call::temporal_run as fault;

/// FR-283, FR-501: the source rendering of the `holds` or aggregate atom
/// `atom` of `node`'s clause, read from its original formula span.
///
/// # Errors
///
/// A fault refusal when `atom` is not a `holds` or aggregate node, or the
/// package records no span or region for it.
#[ix_trace_rs::string_edge]
#[implements("FR-283-AC-18", "FR-283-AC-19", "FR-501-AC-31", "FR-501-AC-32")]
pub fn atom_name(
    package: &fsl_package::CheckedPackage,
    sources: &[Source],
    node: &CheckedTemporalClauseNode,
    atom: FormulaNodeId,
) -> Result<RenderedClauseAtom, Box<RunRefusal>> {
    if !matches!(
        node.clause().formula().nodes().get(atom.index()),
        Some(FormulaNode::Holds | FormulaNode::Aggregate)
    ) {
        return Err(fault("named-atom-is-a-holds-or-aggregate-node"));
    }
    let span = package
        .checker_record()
        .temporal_clause_facts_of(node)
        .and_then(|facts| facts.formula_span(atom))
        .ok_or_else(|| fault("source-atom-has-its-original-formula-span"))?;
    let graph = package.checker_record();
    let declaration = graph
        .checked()
        .occurrences()
        .resolve(&node.identity().clone(), node.claim())
        .and_then(|location| graph.region(location))
        .ok_or_else(|| fault("clause-declaration-has-a-region"))?;
    let region = SourceRegion::new(
        declaration.source().clone(),
        u64::try_from(span.start).map_err(|_| fault("atom-span-fits"))?,
        u64::try_from(span.end).map_err(|_| fault("atom-span-fits"))?,
    )
    .map_err(|_| fault("source-atom-has-an-original-region"))?;
    let missing = || {
        Box::new(RunRefusal::SourceNotSupplied {
            reference: fsl_foundation::SourceIdentity::new(
                region.source().authority(),
                region.source().identity(),
            ),
            clause: Some(node.clause().name().to_owned()),
        })
    };
    let source = sources
        .iter()
        .find(|source| source.reference() == region.source())
        .ok_or_else(missing)?;
    let span = Span {
        start: usize::try_from(region.start()).map_err(|_| missing())?,
        end: usize::try_from(region.end()).map_err(|_| missing())?,
    };
    let name = source.slice(span).map(str::to_owned).ok_or_else(missing)?;
    Ok(RenderedClauseAtom { name, region })
}

/// Caller text or canonical shared text beside its actual selected source region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RenderedClauseAtom {
    /// The monitor atom name under FR-283.
    pub name: String,
    /// The unique expression or actual coarser claim declaration region.
    pub region: fsl_foundation::source::provenance::SourceRegion,
}

/// Render an atom and retain the exact region selected by FR-283's rules.
///
/// # Errors
/// Returns the same source and selection refusals as the original source atom lookup.
pub fn render_clause_atom(
    package: &fsl_package::CheckedPackage,
    sources: &[Source],
    name: &str,
    atom: usize,
) -> Result<RenderedClauseAtom, Box<RunRefusal>> {
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .ok_or_else(|| {
            Box::new(RunRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "monitor",
                    "named-atom-clause-is-declared",
                ),
            ))
        })?;
    let atom = node.clause().formula().node_id(atom).ok_or_else(|| {
        Box::new(RunRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "monitor",
                "named-atom-is-a-formula-node",
            ),
        ))
    })?;
    atom_name(package, sources, node, atom)
}
