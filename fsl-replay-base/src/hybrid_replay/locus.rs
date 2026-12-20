// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own resolution of a hybrid counterexample's `where.locus`
//! to the checked expression term it names (FR-750, FR-1051-AC-2).
//!
//! The producer writes the locus with `hybrid::locus`; the checker reads it
//! back here over the checked graph, with its own search of the claim's and
//! model's expression homes, so a defect in the producer's resolution cannot
//! make a forged document agree with itself.

use fsl_package_base::wire_id::WireGraph;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{HybridFormula, HybridTerm, HybridTermHome};
use ix_trace_rs::implements;
use serde_json::Value;

use super::counterexample::{ExpressionLocus, ExpressionSite, TermLocus};

/// Resolve any emitted term locus in one hybrid counterexample's claim or
/// model expression back to its checked expression path.
#[implements("FR-1051-AC-2")]
pub(crate) fn counterexample_locus(
    graph: &SourceCheckedGraph,
    wire: &WireGraph,
    claim: usize,
    locus: &Value,
    w: &fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<Option<ExpressionLocus>, filament_exact::Stop> {
    let Some((target, ordinal)) =
        super::counterexample::expression_locus_coordinate(wire, locus, w)?
    else {
        return Ok(None);
    };
    Ok(locus_at(graph, claim, &target, ordinal))
}

/// The expression at occurrence `ordinal` of node `target` in the claim's
/// and model's expression homes.
fn locus_at(
    graph: &SourceCheckedGraph,
    claim: usize,
    target: &filament_exact::NodeKey,
    ordinal: u64,
) -> Option<ExpressionLocus> {
    let checked_claim = graph.hybrid_claims().get(claim)?;
    let model = checked_claim.model.get();
    let mut homes = Vec::new();
    let checked_model = graph.hybrid_models().get(model)?;
    for (entry, _) in checked_model.initial.iter().enumerate() {
        homes.push((
            HybridTermHome::Initial { model, entry },
            ExpressionSite::Initial { entry },
        ));
    }
    for (mode, checked_mode) in checked_model.modes.iter().enumerate() {
        homes.push((
            HybridTermHome::Invariant { model, mode },
            ExpressionSite::Invariant { mode },
        ));
        for (variable, _) in checked_mode.rates.iter().enumerate() {
            homes.push((
                HybridTermHome::Rate {
                    model,
                    mode,
                    variable,
                },
                ExpressionSite::Rate { mode, variable },
            ));
        }
        for (transition, checked_transition) in checked_mode.transitions.iter().enumerate() {
            homes.push((
                HybridTermHome::Guard {
                    model,
                    mode,
                    transition,
                },
                ExpressionSite::Guard { mode, transition },
            ));
            for (constraint, _) in checked_transition.resets.iter().enumerate() {
                homes.push((
                    HybridTermHome::Reset {
                        model,
                        mode,
                        transition,
                        constraint,
                    },
                    ExpressionSite::Reset {
                        mode,
                        transition,
                        constraint,
                    },
                ));
            }
        }
    }
    if matches!(
        &checked_claim.activation,
        fsl_semantics::check::HybridActivation::Each { guard: Some(_), .. }
    ) {
        homes.push((
            HybridTermHome::Activation { claim },
            ExpressionSite::Activation,
        ));
    }
    for (capture, _) in checked_claim.captures.iter().enumerate() {
        homes.push((
            HybridTermHome::Capture { claim, capture },
            ExpressionSite::Capture { capture },
        ));
    }
    let mut atoms = Vec::new();
    collect_atoms(&checked_claim.formula, &mut atoms);
    for (atom, _) in atoms.iter().enumerate() {
        homes.push((
            HybridTermHome::ClaimAtom { claim, atom },
            ExpressionSite::ClaimAtom { atom },
        ));
    }
    homes.into_iter().find_map(|(home, site)| {
        let term = graph.hybrid_term_path_at_occurrence(home, target, ordinal)?;
        Some(ExpressionLocus {
            site,
            term: TermLocus {
                term,
                body: Vec::new(),
            },
        })
    })
}

test_support_public!(pub(crate),
/// The checked expression term at a resolved locus.
#[implements("FR-1051-AC-2")]
fn term_at_locus<'a>(
    graph: &'a SourceCheckedGraph,
    claim_index: usize,
    locus: &ExpressionLocus,
) -> Option<&'a HybridTerm> {
    let claim = graph.hybrid_claims().get(claim_index)?;
    let model = graph.hybrid_models().get(claim.model.get())?;
    let root = match locus.site {
        ExpressionSite::Initial { entry } => &model.initial.get(entry)?.condition,
        ExpressionSite::Invariant { mode } => &model.modes.get(mode)?.invariant,
        ExpressionSite::Rate { mode, variable } => model.modes.get(mode)?.rates.get(variable)?,
        ExpressionSite::Guard { mode, transition } => {
            &model.modes.get(mode)?.transitions.get(transition)?.guard
        }
        ExpressionSite::Reset {
            mode,
            transition,
            constraint,
        } => {
            &model
                .modes
                .get(mode)?
                .transitions
                .get(transition)?
                .resets
                .get(constraint)?
                .value
        }
        ExpressionSite::Activation => match &claim.activation {
            fsl_semantics::check::HybridActivation::Each {
                guard: Some(guard), ..
            } => guard,
            _ => return None,
        },
        ExpressionSite::Capture { capture } => &claim.captures.get(capture)?.value,
        ExpressionSite::ClaimAtom { atom } => atom_at(&claim.formula, atom, &mut 0)?,
    };
    let mut current = root;
    for position in &locus.term.term {
        current = match current {
            HybridTerm::Negate(child) | HybridTerm::Not(child) if *position == 0 => child,
            HybridTerm::Arithmetic(_, left, right)
            | HybridTerm::Compare(_, left, right)
            | HybridTerm::Logic(_, left, right) => match position {
                0 => left,
                1 => right,
                _ => return None,
            },
            HybridTerm::Conditional(condition, yes, no) => match position {
                0 => condition,
                1 => yes,
                2 => no,
                _ => return None,
            },
            HybridTerm::Call(_, arguments) => arguments.get(*position)?,
            _ => return None,
        };
    }
    Some(current)
}
);

#[implements("FR-356-AC-5")]
fn collect_atoms<'a>(
    formula: &'a HybridFormula,
    atoms: &mut Vec<&'a fsl_semantics::check::HybridTerm>,
) {
    let mut pending = vec![formula];
    while let Some(node) = pending.pop() {
        match node {
            HybridFormula::Holds(term) => atoms.push(term),
            HybridFormula::Not(inner)
            | HybridFormula::Always(_, inner)
            | HybridFormula::Eventually(_, inner)
            | HybridFormula::Historically(_, inner)
            | HybridFormula::Once(_, inner) => pending.push(inner),
            HybridFormula::Logic(_, left, right)
            | HybridFormula::Until(_, left, right)
            | HybridFormula::Release(_, left, right)
            | HybridFormula::Since(_, left, right)
            | HybridFormula::Triggered(_, left, right) => pending.extend([&**right, &**left]),
        }
    }
}

#[implements("FR-356-AC-5")]
fn atom_at<'a>(
    formula: &'a HybridFormula,
    target: usize,
    seen: &mut usize,
) -> Option<&'a HybridTerm> {
    let mut pending = vec![formula];
    while let Some(node) = pending.pop() {
        match node {
            HybridFormula::Holds(term) => {
                let position = *seen;
                *seen += 1;
                if position == target {
                    return Some(term);
                }
            }
            HybridFormula::Not(inner)
            | HybridFormula::Always(_, inner)
            | HybridFormula::Eventually(_, inner)
            | HybridFormula::Historically(_, inner)
            | HybridFormula::Once(_, inner) => pending.push(inner),
            HybridFormula::Logic(_, left, right)
            | HybridFormula::Until(_, left, right)
            | HybridFormula::Release(_, left, right)
            | HybridFormula::Since(_, left, right)
            | HybridFormula::Triggered(_, left, right) => {
                pending.extend([&**right, &**left]);
            }
        }
    }
    None
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::*;
    use crate::hybrid_replay::stack::{on_small_stack, DEPTH};

    /// TC-902: the atoms of a 100,000-deep claim formula are collected in
    /// order, and the last is found by its position, on a 512 KiB stack, by
    /// the checker's own copy.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn atoms_of_a_deep_claim_formula_are_found_on_a_small_stack_by_the_checker() {
        on_small_stack(|| {
            let atom = |truth| HybridFormula::Holds(HybridTerm::Boolean(truth));
            let mut formula = atom(true);
            for _ in 0..DEPTH {
                formula = HybridFormula::Logic(
                    fsl_semantics::check::LogicOp::And,
                    Box::new(formula),
                    Box::new(atom(false)),
                );
            }
            let mut atoms = Vec::new();
            collect_atoms(&formula, &mut atoms);
            assert_eq!(atoms.len(), DEPTH + 1);
            assert!(matches!(atoms[0], HybridTerm::Boolean(true)));
            assert!(matches!(
                atom_at(&formula, DEPTH, &mut 0),
                Some(HybridTerm::Boolean(false))
            ));
        });
    }
}
