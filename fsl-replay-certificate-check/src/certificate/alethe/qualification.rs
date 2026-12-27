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
        if command.judge(query, ctx)? != Check::Undecided {
            continue;
        }
        let name = match &command.kind {
            CommandKind::Assume { .. } => "assume".to_owned(),
            CommandKind::Anchor => "anchor".to_owned(),
            CommandKind::Define => "define-fun".to_owned(),
            CommandKind::Step(step) => {
                let detail = match (&*step.rule, step.args.first().map(|arg| &**arg)) {
                    ("rare_rewrite" | "hole", Some(Term::Symbol(name))) => {
                        Some(name.trim_matches('"'))
                    }
                    _ => None,
                };
                match detail {
                    Some(detail) => format!("{} ({detail})", step.rule),
                    None => step.rule.to_string(),
                }
            }
        };
        rules.push((index, name));
    }
    Ok(rules)
}
