// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind the existing checker CLI to production source compilation.
#![forbid(unsafe_code)]

use fsl_package::UseEmissionBudget;
use fsl_probability_check::{Command, Compiler};
use fsl_replay_certificate_check::probability_certificate::ProbabilityWork;

struct Production;

impl Compiler for Production {
    type Writer = UseEmissionBudget;

    fn compile(work: ProbabilityWork<'_, '_>) {
        work.compile::<UseEmissionBudget>();
    }
}

fn main() -> Command<Production> {
    Command(Production)
}
