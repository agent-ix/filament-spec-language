// SPDX-License-Identifier: AGPL-3.0-or-later
//! A scripted expansion for in-crate tests: the one state a test names ends
//! its expansion with a stop or a finding, every other state expands as the
//! subject does (FR-101 "Expansion", FR-120). FR-126-AC-29 and AC-30 are
//! stated over a subject whose expansion of one state ends so, which no
//! authored model reaches: a `pre` or `post` reads only the receiver's own
//! fields, so the expansion that precedes it meets the same values.

use std::cell::RefCell;
use std::rc::Rc;

use fsl_eval::simulation::model::{ModelFinding, ModelSimState};
use fsl_eval::simulation::{Cut, Expansion, ExpansionFailure};

/// How a scripted state ends its expansion.
pub enum Script {
    /// The expansion stops.
    Stop(ExpansionFailure),
    /// The expansion records one more finding.
    Finding(ModelFinding),
}

type Rule = Rc<dyn Fn(&ModelSimState) -> Option<Script>>;

thread_local! {
    static RULE: RefCell<Option<Rule>> = const { RefCell::new(None) };
}

/// The script of a test, in force until it drops.
pub struct Scripted;

impl Scripted {
    /// Run every expansion on this thread through `rule`.
    pub fn install(rule: impl Fn(&ModelSimState) -> Option<Script> + 'static) -> Self {
        RULE.with(|slot| *slot.borrow_mut() = Some(Rc::new(rule)));
        Self
    }
}

impl Drop for Scripted {
    fn drop(&mut self) {
        RULE.with(|slot| slot.borrow_mut().take());
    }
}

/// `result`, the expansion of `state`, as the script ends it.
pub(crate) fn apply<T, S>(
    state: &ModelSimState,
    result: Result<(Expansion<T, S, ModelFinding>, Cut), ExpansionFailure>,
) -> Result<(Expansion<T, S, ModelFinding>, Cut), ExpansionFailure> {
    let rule = RULE.with(|slot| slot.borrow().clone());
    let Some(script) = rule.and_then(|rule| rule(state)) else {
        return result;
    };
    match script {
        Script::Stop(stop) => Err(stop),
        Script::Finding(finding) => result.map(|(mut expansion, cut)| {
            expansion.findings.push(finding);
            (expansion, cut)
        }),
    }
}

/// Apply a scripted expansion rule for cross-crate analyzer tests.
#[cfg(feature = "test-support")]
pub fn apply_for_test<T, S>(
    state: &ModelSimState,
    result: Result<(Expansion<T, S, ModelFinding>, Cut), ExpansionFailure>,
) -> Result<(Expansion<T, S, ModelFinding>, Cut), ExpansionFailure> {
    apply(state, result)
}

/// `steps`, the guarded expansion of `state`, with the finding the script
/// names for it: an undefined conjunction is the expansion's `undefined`, a
/// refused one its `refused` (a stop cannot be scripted past the steps).
#[cfg(feature = "test-support")]
pub fn apply_guarded_for_test(
    state: &ModelSimState,
    mut steps: fsl_eval::simulation::model::GuardedSteps,
) -> fsl_eval::simulation::model::GuardedSteps {
    let rule = RULE.with(|slot| slot.borrow().clone());
    if let Some(Script::Finding(finding)) = rule.and_then(|rule| rule(state)) {
        if finding.undefined_contract().is_some() {
            steps.undefined.get_or_insert(finding);
        } else {
            steps.refused.get_or_insert(finding);
        }
    }
    steps
}
