// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-283: caller text at an original checked atom's exact source span.

use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::{Source, Span};
use fsl_semantics::check::{FormulaNode, FormulaNodeId, TemporalClauseNode};
use ix_trace_rs::implements;

use super::RunRefusal;

fn fault(invariant: &'static str) -> Box<RunRefusal> {
    Box::new(RunRefusal::Fault(
        filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
    ))
}

#[ix_trace_rs::string_edge]
#[implements("FR-283-AC-18", "FR-283-AC-19", "FR-501-AC-31", "FR-501-AC-32")]
pub(super) fn atom_name(
    package: &fsl_package::CheckedPackage,
    sources: &[Source],
    node: &TemporalClauseNode,
    atom: FormulaNodeId,
) -> Result<super::RenderedClauseAtom, Box<RunRefusal>> {
    if !matches!(
        node.clause().formula().nodes().get(atom.index()),
        Some(FormulaNode::Holds { .. } | FormulaNode::Aggregate { .. })
    ) {
        return Err(fault("named-atom-is-a-holds-or-aggregate-node"));
    }
    let span = node
        .clause()
        .formula_span(atom)
        .ok_or_else(|| fault("source-atom-has-its-original-formula-span"))?;
    let graph = package.graph();
    let declaration = graph
        .occurrence(node.identity(), node.claim())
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
    Ok(super::RenderedClauseAtom { name, region })
}
