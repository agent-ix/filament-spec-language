# Contributor and session guidance

TRIAGE ALL REQUESTS BEFORE ESCALATING TO USER: DO NOT ESCALATE TRIVIAL ITEMS YOU CAN SOLVE YOURSELF

For unfinished issue references write `Remaining work: #N`; never put a GitHub closing keyword next to an issue number in a negated sentence, because GitHub may still close it.

Read README.md and the owning issue before editing. This is a public prerelease repository, not a released implementation.

Current ownership (owner clarification, 2026-09-08): `contract-agent-core` is
retired; remaining non-temporal work belongs to the current `quire-agent-a/b/c`
sessions. Route inherited contract/integration claims through `quire-agent-c`
and CO01. The distinct `contract-agent-c` retains `tl-*`. Historical ownership
records do not require another transfer from the retired agent. A keeps the
native compiler/model-contract scope; confirm actual shared-repository claims
with C before overlapping edits.

- Preserve authored/source identity and explicit unsupported/incomplete results.
- Use the first specification issue to establish requirements, acceptance fixtures and scoped implementation/CI work before scaffolding speculative crates.
- Inspect existing shared model, contract and Quoin interfaces before duplicating them.
- Do not infer licensing from process or repository boundaries.
- Keep private research, traces and issue links out of public releases.
- Use isolated worktrees for concurrent code sessions; preserve unrelated edits.
- Run the actual build/test commands documented in README.md.
- New integration tests go in the crate that owns the behaviour, in `tests/it/<name>.rs` with a `mod <name>;` line added to the crate root that owns the area, never a new top-level `tests/*.rs` file. Every integration test binary stays under 60,000 lines (all distinct files of its `mod` and `#[path]` tree; `make function-size` runs `arch-lint test-binary-size`, NFR-145), so add a binary or move tests rather than grow one past the limit. In `fsl-eval` and `fsl-semantics`, add the `mod` line to the crate root under `tests/it/` that owns the area (`main.rs`, `temporal.rs`, `model.rs`, plus `qualification.rs` and `protocol.rs` in `fsl-eval`). In `fsl-analyze`, add it to the root that owns the area: `main.rs` (analyze API and CLI), `package_binary.rs`, `oracle_binary.rs`, `model_check_binary.rs`, `state_graph_binary.rs`, `timed_binary.rs`, `zone_binary.rs`, `protocol_binary.rs`, `probabilistic.rs`, `statistical_binary.rs`, `hyper_binary.rs` or `refinement.rs`; the model-check and probabilistic children run with `RUST_MIN_STACK=16777216`, the others without. In `fsl-command`, `main.rs` holds the command API, `run_binary.rs` (`it_run`) the run, replay and size-limit routes, and `export_binary.rs` (`it_export`) the compile and emit routes. The root crate holds only tests that test the root surface, check a repository-wide property, span crates with no owner, or would need a dev-dependency cycle to move; each root test module needs a line with its reason in `tools/arch-lint/root-test-modules.txt`. Its binaries are `main.rs` (`it`), `request_binary.rs` (`it_request`: request, plan and planner surfaces) and `handoff_binary.rs` (`it_handoff`: the `checked-handoff` acceptance modules, built only with that feature).
- Owner directive: qualification checks run locally until stable. The native compiler CI workflow remains manual-dispatch only (`workflow_dispatch`); do not add automatic qualification triggers or dispatch a run without explicit direction. The existing CLA workflow is separate. See NFR-002.

<!-- required-language-policy:start -->
## Required implementation language and containment

Owner directive (2026-09-07): first-party production and possible qualification paths must be **Rust**, including libraries, CLI/tools, generators, validators, canonicalization, result adapters, test assertions and fixture/CI audits. "Glue", prototypes, scripts and tests are not exemptions; a Rust wrapper around non-Rust semantic logic is not remediation.

- Every new TypeScript choice needs explicit owner approval for its exact scope. Any other executable language must be brought to the owner's attention; do not silently introduce or expand it.
- Quoin's existing implementation is explicitly retained for now: **contain its spread, do not schedule a wholesale Quoin rewrite**. Keep new reusable semantics in Rust behind versioned, structured interfaces. Existing Node/TypeScript is not blanket permission for new components or expanded language scope.
- Reuse shared assurance contracts and Quoin evidence ownership; do not recreate local evidence frameworks. Classify each helper as an existing shared capability, a missing reusable capability, or domain-specific logic before porting.
- Complete /specify and /spec-review for the changed requirements/interfaces, resolve findings, then implement and verify. Preserve ongoing work. Do not claim a language port or qualification complete from a policy update.
- Filament repositories/tickets are excluded from this remediation. Model intake consumes the filament-core-data `agent-ix-extraction-frontend` and `agent-ix-semantic-ir` crates; a change to their contracts goes through a filament-core-data ticket.

Existing Quoin retention is the only accommodation recorded here; this block grants no new TypeScript approval.
<!-- required-language-policy:end -->

Owner update (2026-09-09): reviews happen at PR readiness, not at intermediate
implementation checkpoints. This supersedes earlier review-before-implementation
timing instructions. Keep necessary specification and plan changes scoped; do not
create a review or detailed log for every increment. Avoid premature optimization.
Use the requested QUOIN workflows and actual code/Rust review for the PR gate.
At substantial PR checkpoints, run `/code-review`, including the actual
`agent-skills/rust-review/SKILL.md`, and QUOIN `/gap-analysis`. Rust idioms and
code smells are part of that review. For `/spec-review`, select the analyses
applicable to the change; running all seven optional analyses is not required.

Owner update: keep prototype bookkeeping minimal. Use ordinary Git history, PR
links and brief test results. Do not create successor draft files for working history, or record every
intermediate step in status/review logs. Update existing artifacts and tickets for material decisions
and remaining work.

Owner update (2026-09-09): prioritize engineering toward the first proof of
concept. Track incomplete assurance separately from implementation dependencies;
it need not block engineering delivery. Keep routine local checks and PR reviews,
and retain unmet acceptance criteria for the later testing/assurance campaign.

## Trace tag ids

A `#[trace]` tag with a bare id (`TC-196`, `FR-075-AC-4`) names an FSL
artifact. A tag that names a filament-specification requirement or test case
carries the `FSpec-` prefix (`FSpec-TC-196`, `FSpec-FR-151-AC-2`), because
the two repositories number their artifacts independently and the same id
names different artifacts in each.
ESCALATION TRIAGE IS REQUIRED: BEFORE ESCALATING ANY QUESTION TO A USER YOU MUST DETERMINE IF IT REALLY REQUIRES ESCALATION. DO NOT ESCALATE TRIVIAL MATTERS.
