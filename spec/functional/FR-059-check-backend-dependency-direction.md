---
id: FR-059
title: "Check the backend dependency direction across FSL, Contract IR, Runtime and Codegen"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-356
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-401
    type: references
---
# FR-059: Check the backend dependency direction across FSL, Contract IR, Runtime and Codegen

## Description

ADR-011 §3 fixes two forbidden bypasses over the four-repository ecosystem
(FSL, filament-contract-ir, filament-contract-runtime, filament-contract-codegen):

- **FB-05**: no backend (IR, RT or CG) depends on FSL, except CG's normal
  dependency on the FSL layer-6 `replay` facade, the package `fsl-replay`,
  and its normal dependency on `fsl-package` for the types that layer owns,
  such as `ObligationIdentity`.
- **FB-11**: no dependency edge, normal or dev, closes a cycle among the four
  repositories.

FSL SHALL provide a check, runnable over real `cargo metadata` output for the
four repositories, that reports every edge violating FB-05 and every cycle
violating FB-11, and passes only when neither set of findings is non-empty.

## Inputs

- Resolved dependency graphs (`cargo metadata --format-version=1`) for each of
  the four repositories' own manifests.
- Each resolved edge's source repository, target repository, dependency kind
  (normal or dev) and dependency package name.

## Outputs

- An FB-05 report: the list of edges into FSL that are not CG's normal
  dependency on `fsl-replay` or `fsl-package`.
- An FB-11 report: the list of simple cycles over the combined normal+dev
  edge graph of the four repositories, each reported once regardless of which
  repository the cycle is discovered from.
- A pass/fail result: pass exactly when both reports are empty.

## Behavior

The check SHALL classify a resolved package as one of the four repositories by
package name and dependency source URL, treating `filament-contract-model` (the
crate name filament-contract-ir's workspace member publishes under) as
`filament-contract-ir`. When it extracts edges, a package sourced from its own repository, such as
`filament-exact` (`agent-ix/filament-exact`) or `filament-semantic-value`
(`agent-ix/filament-semantic-value`), classifies as no ecosystem repository. These are ADR-011 FB-05's
shared `no_std` leaf crates: the kernel K (§6.1 "K is a leaf") and the
semantic-value leaf SV, whose dependencies are K, ADR-013's one RFC 8785
encoder `filament-canonical`, `serde` and `thiserror`. Neither depends on an FSL
layer or on an IR, RT or CG crate, so an edge into either closes no cycle. Every other package sourced from the FSL repository classifies as
FSL. This exemption is local to edge extraction; the shared `graph::classify`
classifies an FSL-sourced shared leaf as FSL.

The check SHALL treat a `build`-kind dependency as a normal edge for FB-05/
FB-11 purposes, and a `dev`-kind dependency as a dev edge.

The check SHALL treat CG's normal dependencies on the FSL packages
`fsl-replay` and `fsl-package` as the FB-05 exception. CG takes
`ObligationIdentity`, which `fsl-package` owns (QSL-1109, CF-IR-04), from
`fsl-package` directly, because `fsl-replay` does not re-export it; since
`fsl-replay` already depends on `fsl-package`, the second edge adds no crate
to CG's graph (QSL-2166). This is the rule
[FR-356](FR-356-walk-nested-structures-through-one-iterative-walker-toolkit.md)-AC-1
states for the same direction check ("refuses one to any `fsl-*` crate
other than CG's normal edges to `fsl-replay` and `fsl-package`"), which
`tc_arch_lint_direction_004` (`tools/arch-lint/graph.rs`) tests; FR-059-AC-10
and FR-059-AC-1 are read with it as one rule.

The check SHALL report every other CG normal dependency on a package that
classifies as FSL, such as `fsl-eval` or `fsl-semantics`, as an FB-05
violation naming that package.

The check SHALL report a *dev* dependency from CG on FSL, since a dev
dependency is not the stated exception. CG's dependencies on the crates of
`agent-ix/filament-eval` (`filament-eval`, `filament-eval-corpus`, `filament-checked`),
on the semantic-value leaf `filament-semantic-value` (SV, ADR-011 X-11) and on
the other shared leaves classify as no ecosystem repository, so they are no
FB-05 edge. CG names the types FR-401 moves to those leaves, such as
`Category`, from the leaves directly
([FR-401](FR-401-host-the-evaluation-interface-in-the-filament-eval-leaf.md));
`fsl-replay` does not re-export the types FR-401 moves. Among CG's
FSL-owned dependencies, the allowed set is the FSL crates `fsl-replay` and
`fsl-package`, plus the shared leaves `filament-semantic-value` and the `agent-ix/filament-eval`
crates, and no other FSL-owned crate (FR-060, "T12-A and the evaluator
differential corpus"). CG's edges to the other shared leaves, such as
`filament-exact` and `filament-walk`, are not FSL-owned and remain as ADR-011
FB-05 states.

The check SHALL combine normal and dev edges into one directed graph for
FB-11, and SHALL report a cycle exactly once regardless of its rotation or
which repository it started the search from.

The checked-term leaf `filament-checked` (ADR-011 layer C, in the repository
`agent-ix/filament-eval`) is also a shared leaf, sourced from no ecosystem
repository, so an edge into it classifies as no ecosystem repository. When
a resolved IR, RT or CG dependency on `filament-checked` has its `construct`
feature enabled, the check SHALL report that edge as an FB-05 violation: a
backend reads checked terms and never builds one ([FR-400](FR-400-separate-checked-terms-from-the-checker.md),
ADR-011 FB-14).

This check is crate-level only: it establishes that an edge into FSL exists at
all, not that the edge's caller code stays inside the layer-6 `replay` facade.
[FR-060](FR-060-check-fsl-api-surface-boundary.md) verifies the latter.

## Trace ID integrity

`arch-lint trace-ids` SHALL read live and retired acceptance-criterion ids from
Quire's declared trace targets and parsed corpus. It SHALL report unknown ids,
retired ids and path-qualified Rust `trace` attributes as separate findings.
It SHALL not maintain a second text-based criterion list.

## Repository layering policy

The architecture tool SHALL read `spec/architecture/layering.toml` as the
single authority for workspace crate dependency rules. ADR-011 describes the
stage and module design; its crate dependency summaries refer to this policy.
The policy records every workspace package, its layer, qualified-core status,
and allowed normal, dev and build dependency package names. A dev rule adds
test-only edges to the normal allow-list; build rules are explicit. Existing
exact normal-dependency tables remain exact, including third-party packages.
Other rules govern workspace packages and the explicitly named external layer
packages; third-party dependencies are otherwise outside the layer graph.

The local `arch-lint layering --fsl <path>` check SHALL inspect every declared
Cargo dependency, including optional, renamed and target-specific dependencies,
using package identity rather than its Rust import alias. It checks declarations
without feature or target filtering. Thus a permitted feature-gated edge remains
permitted while a forbidden edge cannot disappear when its feature is disabled.

The check SHALL fail with a diagnostic for a missing or malformed policy,
unknown policy fields or versions, duplicate package rules or edges, unknown
allow-list targets, a missing or new workspace package, and every forbidden
edge. A missing policy or incomplete coverage SHALL NOT produce success.
`make arch-lint-layering` SHALL run the local check independently of existing
aggregate checks. The cross-repository direction check remains
a separate command requiring the other repositories' checkouts.

ADR-039's base and spine packages are covered by the same complete layering
policy when their real source moves and their workspace manifests are
registered. Their normal, dev and build edges remain distinct; test-only
features do not permit a shipped dependency to expose test support. Each new
library is checked independently with its default features, rather than
relying on feature unification with the retained facade.

For this staged extraction, the compiler's privacy errors identify the exact
crate-private definitions used across the new boundary. One regenerated
machine-readable list supplies both the existing widened-item rows and the
change's evidence, naming each actual higher caller. There is no pre-cut
private-item census. Definitions with no higher user retain crate-private
visibility. The source checks of AC-25 still determine whether each widened
row is justified; neither a compiler error alone nor an import substitutes
for that caller check. The lower source-root plans enforce zero upward and
sideways references. Measure the largest cycle independently in each
crate root. The split must remove newly cyclic modules outside the
original component of 19. Existing size allowances move only with their
owning source sites.

A `fault` module is a file `fault.rs`, any file under a `fault` directory, or
an inline `mod fault`. A `fault` module SHALL build only fault identities,
attach source errors, or wrap an identity in
`fsl_foundation::diagnostic::StageFailure<R>` for any `R`. It SHALL name nothing
outside `core`, `alloc`, `std`, `ix_trace_rs`, `filament_exact`,
`filament_semantic_value::catalog`, `fsl_foundation::diagnostic` and its own
items, whether by import, re-export or qualified path. A constructor that
returns a domain error belongs to the module that declares that error or to a
module that raises it. A crate has at most one designated `fault` module.

The `arch-lint fault-helpers --fsl <path> --base <revision>` check SHALL parse
changed FSL Rust source with the Rust AST and reject a newly added free
`fault` or `malformed` helper outside the crate's one designated `fault`
module when its return type names `InternalFault` or `FaultEnvelope`, after
the `use` renames and `type` aliases of the same file are resolved. This module
may be nested; a second distinct `fault` module path in the crate is rejected.
Methods and unchanged baseline helpers do not count as additions.

The same command SHALL check the direction rule over every `fault` module
under the `src` directory of every workspace member, without a base revision.
It reads every `use` and `pub use` leaf and every path that has two or more
segments or starts with `crate`, `super`, `self` or `::`. It rejects glob
imports, `extern crate`, a `#[path]` attribute on a module, and every macro
other than these `core`, `alloc` and `std` macros: `assert`, `assert_eq`,
`assert_ne`, `concat`, `debug_assert`, `debug_assert_eq`, `debug_assert_ne`,
`format`, `format_args`, `matches`, `panic`, `stringify`, `unreachable`, `vec`,
`write` and `writeln`. The tokens of a permitted macro are held to the same
path rule. A `clippy`, `rustfmt` or `diagnostic` tool attribute, and a
`clippy`, `rustfmt` or `rustdoc` lint name inside an attribute, is not a path
to an item; the other paths in an attribute's arguments are held to the rule.

Both checks SHALL exclude `#[test]` items and `cfg` predicates that require the
`test` predicate, but SHALL NOT exclude `cfg(not(test))` or a predicate that
can also be enabled without `test`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-059-AC-1 | A graph with only CG's normal dependency on `fsl-replay`, and no cycle, reports both FB-05 and FB-11 clean. | Test (TC-156) |
| FR-059-AC-2 | Any normal or dev edge from IR or RT into FSL is reported as an FB-05 violation. | Test (TC-156) |
| FR-059-AC-3 | A *dev* edge from CG into FSL is reported as an FB-05 violation; the stated exception covers only CG's normal edge. | Test (TC-156) |
| FR-059-AC-4 | A 2-repository or longer cycle over normal and/or dev edges among the four repositories is reported exactly once as an FB-11 violation, however many repositories the search starts from. | Test (TC-156) |
| FR-059-AC-5 | An acyclic graph with edges only running toward FSL and CG reports no FB-11 violation. | Test (TC-156) |
| FR-059-AC-6 | Run against the real, current-head resolution of filament-contract-ir's manifest, the check reports no FB-05 edge from IR into FSL and no FB-11 cycle between FSL and IR, since neither IR manifest declares an FSL dependency (ADR-011 OBS-029). Resolving FSL's own workspace manifest through the same edge-resolution path the check uses for `--fsl` yields FSL's normal edge on the git-sourced `filament-contract-model`, classified as FSL → IR, the permitted direction. | Test (TC-156) |
| FR-059-AC-8 | A resolved RT dependency on the git-sourced `filament-exact` yields no edge and no finding; a resolved RT dependency on another crate sourced from the FSL repository, such as `fsl-eval`, yields an RT → FSL edge reported as an FB-05 violation. | Test (TC-156) |
| FR-059-AC-9 | A resolved RT dependency on the git-sourced `filament-semantic-value` yields no edge and no finding; resolved RT dependencies on `fsl-eval` and on `fsl-semantics`, from the same FSL source, each yield an RT → FSL edge reported as an FB-05 violation. | Test (TC-156) |
| FR-059-AC-10 | A graph in which CG has normal dependencies on `fsl-replay` and on `fsl-eval`, both sourced from the FSL repository, on `filament-semantic-value` sourced from `agent-ix/filament-semantic-value`, and on `filament-eval` and `filament-eval-corpus` sourced from `agent-ix/filament-eval`, reports exactly one FB-05 violation, the CG → FSL edge via `fsl-eval`; the same graph without the `fsl-eval` dependency reports FB-05 clean. | Test (TC-156) |
| FR-059-AC-11 | Run against the real, current-head resolution of filament-contract-codegen's manifest, every CG normal dependency sourced from the FSL repository, `agent-ix/filament-semantic-value` or `agent-ix/filament-eval` is `fsl-replay`, `fsl-package`, `filament-semantic-value` or a crate of `agent-ix/filament-eval`; its only CG → FSL normal edges are via `fsl-replay` and `fsl-package`, and the check reports no FB-05 edge from CG. | Test (TC-156) |
| FR-059-AC-12 | The layering command reads the policy at runtime: removing a permitted edge causes a real workspace manifest using that edge to fail, and restoring it passes. Normal, build and dev dependencies are distinguished, including the existing dev-only edges and exact normal tables. | Test |
| FR-059-AC-13 | The layering command rejects a missing policy, unknown fields or version, duplicate package rules or edges, and unknown allow-list targets with a diagnostic rather than accepting an empty or partial policy. | Test |
| FR-059-AC-14 | Every workspace package has exactly one policy rule; removing a rule, adding an unclassified member, or naming a nonexistent workspace package fails with that package's name. | Test |
| FR-059-AC-15 | Forbidden optional, target-specific, renamed, normal and build dependencies fail naming the depending package, dependency package and kind; an allowed dev-only dependency passes as dev and fails as normal or build. | Test |
| FR-059-AC-16 | The AST-based `fault-helpers` check fails a new free `fault` or `malformed` helper outside the crate's designated `fault` module when its return type names `InternalFault` or `FaultEnvelope`, directly, inside another type, by `use` rename or by a same-file `type` alias, and fails a second distinct `fault` module path in a crate. It passes a domain-typed helper elsewhere, new helpers in the one designated module including a nested path, methods and unchanged baseline helpers; excludes `#[test]` and `cfg` predicates that require `test`, but counts `cfg(not(test))` and predicates that can be enabled without `test`. | Test |
| FR-059-AC-17 | The check fails, naming the rule, file, line and path, when non-test code of a `fault` module names anything outside the permitted set by `use`, `pub use` or qualified path, including inside a permitted macro or an attribute's arguments, or has a glob import, `extern crate`, a `#[path]` module or a macro outside the permitted list; the permitted forms, tool attributes included, pass. | Test |
| FR-059-AC-18 | Run over this workspace, the check scans exactly the workspace's `fault` modules and reports no violation of AC-17. | Test |
| FR-059-AC-19 | Invoked as `arch-lint crate-split <plan>`, the static source check reads the selected plan, requires every source module to have a planned crate, resolves crate-root, `self`, `super`, grouped-use and re-export paths, and fails when upward references, sideways references or the largest top-level module cycle exceed the plan's ratchets. Downward references pass. Any configured path-consumer inventory is checked against the crate named in that plan. | Test |
| FR-059-AC-20 | The layering command reads each configured module-direction rule and its module ownership plan, resolves Rust source references including re-exports and `super::` paths, and fails when upward or sideways references exceed the rule's configured ratchets. References toward lower-ranked modules pass. Changes to the committed module ratchets are reviewed as baseline changes and may only lower or remove them. | Test and policy review |
| FR-059-AC-21 | `arch-lint trace-ids` gets live and retired acceptance-criterion ids from the Quire traceability model and parsed corpus, and reports unknown ids, retired ids and path-qualified Rust `trace` attributes with distinct findings. A bare marker for a live criterion passes. | Test |
| FR-059-AC-22 | `arch-lint default-feature-lib` checks each workspace package with a library target alone, as `cargo check -p <package> --lib` with default features, and fails naming every package that does not compile. A library that calls an item another workspace member only enables behind a feature fails, although the workspace build passes. The `arch-lint-guards` Make target runs this as a separate named prerequisite before `arch-lint guards`, so the check remains covered without being a guard rule. | Test |
| FR-059-AC-23 | For a plan file's settlement-vocabulary table, the source check reports a forbidden engine crate when it names a listed settlement item in a definition, path, `use` import (including aliases), or method call; the adapter line ratchet and named checker exception still apply. | Test |
| FR-059-AC-24 | For a plan file's mirrored-module owner table, the source check fails when a module of a listed name under the plan's source is planned for a crate the entry does not list, or when a workspace crate root other than the plan's source and the entry's listed sources holds a root module of that name. | Test |
| FR-059-AC-25 | For a crate-split plan that names its packages, `arch-lint crate-split` fails when a package other than the facade and its split crates depends on a split crate, except that the eight registered engine packages `fsl-engine-arms`, `fsl-engine-explicit`, `fsl-engine-kernel`, `fsl-engine-plan`, `fsl-engine-probabilistic`, `fsl-engine-protocol`, `fsl-engine-statistical` and `fsl-engine-zone` may depend on `fsl-replay-base` only in kinds the existing layering policy permits. Normal permission also permits dev; build requires its own permission. All eight roots and the base must be registered, even without an optional items file; missing registration diagnoses. Every declared edge is checked, including aliases, workspace inheritance, optional dependencies and target tables, naming the actual target, kind and declaration location. The engines may not depend on the higher facade or higher split crates in any kind. Source aliases and re-exports are followed to their defining owner, including default-off feature code; canonical base vocabulary aliases pass, and hidden upper behavior diagnoses both the written facade route and resolved upper owner. The check also fails when the facade re-exports a widened item, when a widened operation constructs an owned verdict (including a wrapped result), when a caller is absent from the closed list formed by `widened` and `also_called_by`, when a widened item has no caller in the higher crate its `widened` row names, when a `#[doc(hidden)] pub` item of a split crate has no `widened` row, and when such a row names no such item (ADR-039 criterion 3). During extraction, a row may name the physical facade as its caller only when a non-test reference occurs in a module or item whose longest ownership-plan prefix has a higher rank than the defining split crate; an import alone or an unclassified caller does not suffice. Nested inline modules and item-specific prefixes participate in that lookup. The check follows private aliases and Serde deserialize_with paths. A hidden extension trait imported as _ requires a reference to a member in the importing scope. A method or field counts as called when the named crate has a call or access of the same bare name, whatever its receiver; a facade occurrence must also meet that rank check. | Test |

For AC-25's private probability scenario boundary, the declared workspace
feature graph SHALL keep `fsl-engine-probabilistic/test-support` out of the
engine's default feature closure and out of every normal/build consumer's
default or ordinary-feature closure, including transitive forwarding. An
explicit `test-support` feature may forward to `test-support`; dev-only
activation is permitted. Renamed and inherited dependency features, optional
dependency activation and weak `dependency?/feature` forwarding participate.
Normal target and host/build unification follows the workspace resolver. Declared target
conditions are combined conservatively; external feature bodies are outside
this workspace check and are not evidence of a resolved dependency graph.

AC-25 distinguishes a preserved public signature from a widening. A
`preexisting_public` record must identify the landed pre-cut commit, source
file, original public path and public signature bound. The check reads the
pinned source and verifies the original public module, hidden public struct
and bound there and at the defining owner, together with the original facade
export. The recorded case is `fsl_replay::outcome::FormatOutcomeRefusal`,
required by `OutcomeDocument::from_format`. An unverified or duplicate record
fails. This classification neither admits new public items nor supplies a
higher caller for newly widened items.

AC-25 also admits one explicitly typed `test_support` item, distinct from a
normal widening: `fsl_replay_clause::test_support::undefined_finite_kernel_report`.
It is an ordinary public, default-off `test-support` operation with exactly no
parameters, generics or receiver. It returns
`Result<spine::clause::ClauseRunReport, String>` with the original fixture
failure text on error. Only the four test callers assert success.
Its fixed canonical Undefined finite fixture
uses the unchanged private source runner; no source, flag, callback, evidence,
constructor or other configurable input is admitted. The record names its four
actual registered facade test functions, which must call it directly. Missing,
invented, import-only, unregistered or production callers fail, as do facade
re-exports (including module aliases and globs), an ungated operation, a wrong
return type or a default-enabled feature. The existing
`no_shipped_dependency_enables_test_support` guard additionally proves that no
normal or build dependency activates the feature. This closed scenario grants
no general test-support waiver and does not alter normal widened-item rules.

## Dependencies

- ADR-011 §3 FB-05, FB-11 and §7.1 T-12
  (`ix://agent-ix/filament-spec-language/ADR-011`).
- [FR-060](FR-060-check-fsl-api-surface-boundary.md) checks the FB-05
  exception's call-site boundary.
- [FR-356](FR-356-walk-nested-structures-through-one-iterative-walker-toolkit.md)-AC-1
  states the same `fsl-replay` and `fsl-package` FB-05 exception for the
  direction check.
