// SPDX-License-Identifier: AGPL-3.0-or-later
//! Names every unchecked command using the actual checker decisions.

use super::{Check, CommandKind, Interrupt, Proof, Query, Term};
use fsl_eval::context::EvalContext;

pub(in crate::certificate) fn unchecked_rules(
    proof: &Proof,
    query: &Query,
    ctx: &EvalContext<'_>,
) -> Result<Vec<(u64, String)>, Interrupt> {
    let mut rules = Vec::new();
    for (index, command) in (0_u64..).zip(&proof.commands) {
        if command.judge(query, ctx)? == Check::Undecided {
            let CommandKind::Step(step) = &command.kind else {
                unreachable!("only a proof step can have an unchecked rule");
            };
            let detail = matches!(&*step.rule, "rare_rewrite" | "hole")
                .then(|| step.args.first())
                .flatten()
                .and_then(|arg| match &**arg {
                    Term::Symbol(name) => Some(name.trim_matches('"')),
                    _ => None,
                });
            let name = match detail {
                Some(detail) => format!("{} ({detail})", step.rule),
                None => step.rule.to_string(),
            };
            rules.push((index, name));
        }
    }
    Ok(rules)
}
