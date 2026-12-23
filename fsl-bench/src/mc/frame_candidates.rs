// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120's directly solved assignments beside equivalent, ineligible reference
//! clauses. Both forms use the current engine; preparation is outside timing.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_cst::ParserContext;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::{Expansion, ExpansionFailure, TransitionSystem};
use ix_trace_rs::implements;

use super::{fail, operation, AxisError};
use crate::world::{Model, World};

/// The two assignment shapes in FR-120-AC-29 and FR-120-AC-30.
#[derive(Clone, Copy, Debug)]
pub enum Assignment {
    /// Both fields are assigned their other's pre-state value.
    Swap,
    /// Only `a` is assigned; every value of `b` remains a candidate.
    Step,
}

impl Assignment {
    /// The benchmark's operation label.
    pub fn name(self) -> &'static str {
        match self {
            Self::Swap => "swap",
            Self::Step => "step",
        }
    }
}

/// One Cell with `a` and `b` over `Int[0, range]` and one assignment
/// operation, in solved form or the equivalent `(post) = true` reference
/// form. At range 99 the initial values are AC-29's `a` 3, `b` 5.
///
/// # Errors
/// [`AxisError`] if the range is below 3 or a layer refuses the fixture.
#[implements("FR-120-AC-33")]
pub fn assignment(
    shape: Assignment,
    range: u32,
    enumerated: bool,
    parser: &ParserContext,
) -> Result<World, AxisError> {
    if range < 3 {
        return Err(AxisError("assignment range must be at least 3".to_owned()));
    }
    let posts: &[(&str, &str)] = match shape {
        Assignment::Swap => &[("A", "self.a = pre(self.b)"), ("B", "self.b = pre(self.a)")],
        Assignment::Step => &[("A", "self.a = pre(self.a) + 1")],
    };
    let name = shape.name();
    let mut body = String::new();
    if matches!(shape, Assignment::Step) {
        body.push_str(&format!(
            "pre Range using v on M::Cell::{name} {{ self.a <= {} }}\n",
            range - 1
        ));
    }
    for &(clause, post) in posts {
        let post = if enumerated {
            format!("({post}) = true")
        } else {
            post.to_owned()
        };
        body.push_str(&format!(
            "post {clause} using v on M::Cell::{name} {{ {post} }}\n"
        ));
    }
    Ok(World::build_with_context(
        &Model {
            package: "bench/assignments".to_owned(),
            object: "Cell".to_owned(),
            population: "cells".to_owned(),
            symmetric: false,
            integers: vec![("Digit".to_owned(), 0, i64::from(range))],
            fields: vec![
                ("a".to_owned(), "ix://bench/assignments/Digit".to_owned()),
                ("b".to_owned(), "ix://bench/assignments/Digit".to_owned()),
            ],
            operations: vec![operation(name, &["a", "b"])],
            profiles: String::new(),
            body,
            objects: vec![(
                "k1".to_owned(),
                vec![
                    ("a".to_owned(), i64::from(3.min(range - 1))),
                    ("b".to_owned(), i64::from(5.min(range))),
                ],
            )],
            unrelated: 0,
        },
        parser,
    )?)
}

/// An admitted system and initial state, prepared before timing one expansion.
pub struct Prepared<'a> {
    system: ModelSystem<'a>,
    initial: ModelSimState,
}

impl<'a> Prepared<'a> {
    /// Admit the fixture with a caller-selected candidate budget.
    ///
    /// # Errors
    /// [`AxisError`] when admission fails or there is not exactly one initial state.
    #[implements("FR-120-AC-33")]
    pub fn new(world: &'a World, max_candidates: u64) -> Result<Self, AxisError> {
        let mut request = world.simulation();
        request.limits.expansion.max_candidates = max_candidates;
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let mut context = crate::route::root(&bounds);
        let system =
            ModelSystem::new(request, &mut context).map_err(|error| fail("system", error))?;
        let initial = system
            .try_initial(&mut context)
            .map_err(|stop| fail("ModelSystem::try_initial", stop))?;
        let [initial] =
            <[_; 1]>::try_from(initial).map_err(|states| fail("one initial state", states))?;
        Ok(Self { system, initial })
    }

    /// Expand the prepared initial state once, without intake or state preparation.
    ///
    /// # Errors
    /// The engine's original [`ExpansionFailure`] if the expansion exhausts its budget.
    #[implements("FR-120-AC-33")]
    pub fn expand(
        &self,
    ) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionFailure> {
        let bounds = crate::route::bounds(crate::world::AMPLE);
        let mut context = crate::route::root(&bounds);
        self.system.successors(&self.initial, &mut context)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::simulation::ExpansionLimit;
    use ix_trace_rs::trace;

    fn assert_pair(range: u32, shape: Assignment) {
        let parser = ParserContext::new();
        let solved = assignment(shape, range, false, &parser).expect("solved fixture builds");
        let reference = assignment(shape, range, true, &parser).expect("reference fixture builds");
        let values = u64::from(range) + 1;
        let solved_candidates = match shape {
            Assignment::Swap => 1,
            Assignment::Step => values,
        };
        let reference_candidates = values * values;
        let mut completed = Vec::new();
        for (world, candidates) in [
            (&solved, solved_candidates),
            (&reference, reference_candidates),
        ] {
            // One argument-vector charge, no result-pair charge. The two
            // adjacent budgets observe the real engine's exact charge.
            let exact = Prepared::new(world, candidates + 1).expect("system admits");
            let expansion = exact.expand().expect("the exact charge fits");
            assert_eq!(
                u64::try_from(expansion.successors.len()).expect("successor count fits"),
                solved_candidates
            );
            assert!(expansion.findings.is_empty(), "{:?}", expansion.findings);
            let short = Prepared::new(world, candidates).expect("system admits");
            assert_eq!(
                short
                    .expand()
                    .expect_err("one missing charge must stop")
                    .limit(),
                Some(ExpansionLimit::MaxCandidates)
            );
            let successors: Vec<_> = expansion
                .successors
                .iter()
                .map(|(transition, state)| {
                    let bounds = crate::route::bounds(crate::world::AMPLE);
                    let context = crate::route::root(&bounds);
                    (
                        transition.clone(),
                        exact
                            .system
                            .state_key(state, IdentityLimits::default(), &context)
                            .expect("a canonical state key")
                            .0,
                        state
                            .reached_by()
                            .expect("a completed assignment records its step effect")
                            .clone(),
                    )
                })
                .collect();
            completed.push((successors, expansion.findings));
        }
        assert_eq!(
            completed[0].0, completed[1].0,
            "ordered successors, including every transition, state key and step effect"
        );
        assert_eq!(
            completed[0].1.len(),
            completed[1].1.len(),
            "both findings lists are empty"
        );
    }

    #[test]
    #[trace("FR-120-AC-33")]
    fn assignment_benchmarks_observe_exact_charges_and_equal_successors() {
        for range in [3, 10, 30, 99] {
            for shape in [Assignment::Swap, Assignment::Step] {
                assert_pair(range, shape);
            }
        }
    }
}
