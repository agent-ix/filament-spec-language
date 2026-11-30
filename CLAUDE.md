# Contributor guidance

TRIAGE ALL REQUESTS BEFORE ESCALATING TO USER: DO NOT ESCALATE TRIVIAL ITEMS YOU CAN SOLVE YOURSELF

Follow [AGENTS.md](AGENTS.md) for repository instructions.

For unfinished issue references write `Remaining work: #N`; never put a GitHub closing keyword next to an issue number in a negated sentence, because GitHub may still close it.

Keep prototype bookkeeping minimal. Use ordinary Git history, PR links and brief
test results. Do not create successor draft files for working history, or record every
intermediate step in status/review logs.
Update existing artifacts and tickets for material decisions and remaining work.
Reviews happen at PR readiness.

At substantial PR checkpoints, `/code-review` includes the actual
`agent-skills/rust-review/SKILL.md`; QUOIN `/gap-analysis` is also required.
Choose applicable `/spec-review` analyses rather than automatically running all
seven optional analyses. Rust idioms and code smells remain review requirements.
ESCALATION TRIAGE IS REQUIRED: BEFORE ESCALATING ANY QUESTION TO A USER YOU MUST DETERMINE IF IT REALLY REQUIRES ESCALATION. DO NOT ESCALATE TRIVIAL MATTERS.
