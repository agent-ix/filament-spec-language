# Contributor and session guidance

TRIAGE ALL REQUESTS BEFORE ESCALATING TO USER: DO NOT ESCALATE TRIVIAL ITEMS YOU CAN SOLVE YOURSELF

For unfinished issue references write `Remaining work: #N`; never put a GitHub closing keyword next to an issue number in a negated sentence, because GitHub may still close it.

Read README.md and the owning issue before editing. The README `## Crates` section is the crate map: it says which crate owns what and where new code goes.

- Preserve authored/source identity and explicit unsupported/incomplete results.
- Inspect existing shared model, contract and Quoin interfaces before duplicating them.
- Do not infer licensing from process or repository boundaries.
- Keep private research, traces and issue links out of public releases.
- Use one worktree per ticket; preserve unrelated edits.
- Run focused tests for the crates and modules you changed: `cargo xtask merge-gate-recipe --workspace . <changed-path>...` prints them. Do not run whole crate or workspace suites, or `make ci`, as a pull request check. See CONTRIBUTING.md.
- New integration tests go in the crate that owns the behaviour, in `tests/it/<name>.rs`, never a new top-level `tests/*.rs` file. Add the `mod <name>;` line to the `[[test]]` root in that crate's `Cargo.toml` that owns the area. Every integration test binary stays under 60,000 lines (all distinct files of its `mod` and `#[path]` tree; `make function-size` runs `arch-lint test-binary-size`, NFR-145), so add a binary or move tests rather than grow one past the limit. The root crate holds only tests that test the root surface, check a repository-wide property, span crates with no owner, or would need a dev-dependency cycle to move; each root test module needs a line with its reason in `tools/arch-lint/root-test-modules.txt`.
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

Reviews happen at PR readiness. Each PR gets one independent review, scoped to the change; Rust idioms and code smells are part of it. Keep bookkeeping minimal: use ordinary Git history, PR links and brief test results, and update existing artifacts and tickets for material decisions and remaining work.

## Trace tag ids

A `#[trace]` tag with a bare id (`TC-196`, `FR-075-AC-4`) names an FSL
artifact. A tag that names a filament-specification requirement or test case
carries the `FSpec-` prefix (`FSpec-TC-196`, `FSpec-FR-151-AC-2`), because
the two repositories number their artifacts independently and the same id
names different artifacts in each.

Tag each new test with the criterion it asserts, `#[trace("FR-n-AC-m")]`;
name the criterion, not only the requirement. A function that implements a
criterion carries the bare `#[implements("FR-n-AC-m")]` after
`use ix_trace_rs::implements;`. The trace tools do not read a path-qualified
attribute.
ESCALATION TRIAGE IS REQUIRED: BEFORE ESCALATING ANY QUESTION TO A USER YOU MUST DETERMINE IF IT REALLY REQUIRES ESCALATION. DO NOT ESCALATE TRIVIAL MATTERS.
