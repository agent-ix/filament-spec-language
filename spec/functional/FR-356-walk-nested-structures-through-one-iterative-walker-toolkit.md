---
id: FR-356
title: "Walk nested structures through one iterative walker toolkit"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-027
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-256
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-258
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-460
    type: depends_on
  - target: ix://agent-ix/filament-walk/FR-356
    type: depends_on
---
# FR-356: Walk nested structures through one iterative walker toolkit

## Description

FSL SHALL walk every nested structure iteratively, in arena order or on one
shared `no_std` walker toolkit, the crate `filament-walk` in its own repository,
`agent-ix/filament-walk`, so that no walk's native stack use grows
with the input's depth (ADR-030 D-1 items 2, 6 and 7; FSpec FR-460). The
toolkit's own behaviour (arena order, the walker, its Kani harnesses;
agent-ix/filament-walk FR-356, all its ACs, TC-898, TC-899) is specified and
tested in that repository. The qualified core (the S0 to S4 checker, the prove path and the certificate
checkers; ADR-029 CB-2) is iterative only. Outside the core, growing the
stack on demand is a justified exception through one wrapper.

## Use case

A specification author writes a 100,000-term sum, or a 100,000-deep `Option`
type, and compiles it under limits raised to fit (US-027). Every stage that
walks it, from the parser through the checker to the prove path, runs that
walk on the toolkit's heap stack, so the compile finishes or stops with a
limit outcome naming its setting, and never overflows the stack. An
assessor who qualifies the core reads one Kani-verified traversal instead of
a hand-written stack in each walk.

## Behavior

1. **Arena order.** Moved to `agent-ix/filament-walk` (FR-356 Behavior 1).
2. **The walker toolkit.** Moved to `agent-ix/filament-walk` (FR-356 Behavior 2).
3. **One shared leaf crate.** FSL SHALL depend on `filament-walk`, the
   `#![no_std]` shared leaf that depends only on `core` and `alloc`, as a git
   dependency at `branch = "main"` of `agent-ix/filament-walk` (ADR-011 §6.1
   layer W), so FSL, IR, CG and RT each depend on it without depending on
   any `fsl-*` crate (ADR-011 FB-05). `filament-exact` stays a leaf with no dependency and keeps
   its hand-written iterative traits (ADR-030 D-4.7).
4. **Kani-verified.** Moved to `agent-ix/filament-walk` (FR-356 Behavior 4).
5. **Iterative only in the core.** No walk in the qualified core SHALL grow
   or switch the native stack, and no crate in the core SHALL depend on
   `stacker` or on `fsl-walk-grow`, directly or through a feature.
6. **One `maybe_grow` wrapper outside the core.** Outside the core, a walk
   whose conversion to the toolkit is awkward MAY recurse natively through
   the `maybe_grow` wrapper. The wrapper SHALL be the only item of the crate
   `fsl-walk-grow`, a std-only FSL crate outside the qualified core (ADR-011
   §6.1 layer WG) that depends only on `stacker`. It grows the stack on
   demand, and is a plain call of its closure under `cfg(kani)`. It has no
   `no_std` build, since no `no_std` crate may depend on it. It is not a
   shared leaf: only FSL's crates outside the core depend on it, and
   `filament-walk` stays `#![no_std]` with no features. No other code SHALL
   call `stacker`.
   Each call site of the wrapper SHALL have a test that drives a 100,000-deep
   recursion through it on a thread with a 512 KiB stack.
7. **Deep tests on every public core entry point.** Each public entry point
   of the qualified core SHALL have a test that runs a 100,000-deep input
   through it on a thread with a 512 KiB stack, under limits raised to fit
   the input, so leftover or hidden recursion fails at test time.
8. **Deep-input fuzz target.** FSL SHALL ship a fuzz
   target that generates deeply nested FSL sources (nested brackets, sums,
   `else if` chains, nested `let`s and nested `Option` types) and drives
   each through the S1 parser and the S3 checker.
9. **Recursion scan gate.** FSL SHALL provide a Rust `xtask` source scan that
   identifies production functions with a direct recursive call and named
   aggregate types whose fields form a recursive ownership cycle. When such
   an aggregate is found, FSL SHALL report it whether or not it has an
   explicit `Drop` implementation, because Rust still drops its fields after
   that implementation returns. When tracing a recursive field path, the
   scan SHALL resolve non-generic named type aliases and in-crate
   `use path::Item as Alias` renames, including alias chains. The scan SHALL
   compare these findings with
   a checked-in allowlist whose entries identify the finding and give a
   concrete reason the recursion is bounded or otherwise permitted. New
   findings, stale allowlist entries, source parse failures and malformed
   allowlist entries SHALL fail the gate. This scan is a guard for these
   syntactic candidates; it does not claim to prove the absence of mutual or
   dynamically dispatched function recursion, recursion generated by macros,
   or recursion hidden behind external crate implementations.
10. **Expression fold.** `fsl-forms::Expression` SHALL expose an iterative
    bottom-up `fold` whose callback receives an `ExprRef` and the folded
    results of that node's direct children, then returns a cloneable result
    (`T: Clone`) for that node. The child results SHALL follow
    `ExprNode::children()` order. When `Expression::fold` runs, FSL SHALL visit
    each arena node once, in ascending `ExprId` order, and return the root
    node's result. A valid `Expression` is a tree, so each child `ExprId` has
    one parent and occurs once in its parent's child positions. Its own traversal SHALL
    complete for a 100,000-deep expression on a thread with a 512 KiB stack;
    callback stack safety is outside this requirement.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-356-AC-1 | arch-lint's direction check admits an IR, RT or CG edge to `filament-walk`, sourced from `agent-ix/filament-walk`, and refuses one to any `fsl-*` crate other than CG's normal edges to `fsl-replay` and `fsl-package` (FB-05). The crate's own `no_std` build, features and dependency tree are AC-1 of `agent-ix/filament-walk` FR-356. | Test (`tools/arch-lint`: `tc_arch_lint_metadata_009`, `tc_arch_lint_direction_004`) |
| FR-356-AC-5 | Each public entry point of the qualified core (the S0 to S4 checker, the prove path and the certificate checkers) has a test that runs a 100,000-deep input through it on a thread with a 512 KiB stack, under limits raised to fit, and returns its result. No crate in the core depends on `stacker` or on `fsl-walk-grow`, either in its own `cargo tree` or in the resolved workspace build, and arch-lint's direction check refuses a core crate's edge to `fsl-walk-grow`. | Test (TC-902) |
| FR-356-AC-6 | `fsl-walk-grow`'s `maybe_grow` called on a 100,000-deep native recursion completes on a thread with a 512 KiB stack, and is a plain call of its closure under `cfg(kani)`. Each call site of `maybe_grow` outside the core has a test driving a 100,000-deep recursion through it on a thread with a 512 KiB stack, and no code outside `maybe_grow` calls `stacker`. | Test (TC-902) |
| FR-356-AC-7 | The deep-input fuzz target generates sources nested from 1 to 100,000 levels deep and drives each through the S1 parser and the S3 checker. A run of 10,000 inputs ends with every input returning a result or a stated limit outcome, and no panic, abort or stack overflow. | Test (TC-903) |
| FR-356-AC-8 | The Rust `xtask` scan parses every production Rust source file in the FSL workspace, excluding generated/vendor files, fuzz targets, test-only code, the test-only workspace members `fsl-bench`, `fsl-proptest-policy`, `fsl-certificate-mutation`, `fsl-definitional-reference`, `tools/fsl-hybrid-test-provider` and `tools/qsl3300-drop-profile`, and the root `tests/fixtures` members `checked-closure-consumer`, `hyper-query-consumer`, `facade-contract-consumer` and `smt-proof-consumer`. It reports each directly recursive function and each named aggregate type whose recursive ownership path passes through `Box<T>`, `Vec<T>`, `Option<T>` or `Arc<T>`. Direct function calls are resolved to the containing function: bare-name calls identify free-function recursion only when no lexical value binding shadows the name, including bindings from parameters, closures, local `let`, `for`, match arms, `if let`, `while let`, and local `fn`, `const`, `static` or `use` items; method recursion requires a `self`, `Self::` or qualified self-type path; a bare method-name call may resolve to a same-named free function and is not treated as method recursion. When tracing recursive type paths, it resolves non-generic named type aliases and explicit in-crate `use path::Item as Alias` renames, including alias chains. It resolves local `crate::`, `self::`, `super::` and module-relative type paths to their declared local module; a qualified external path is not reduced to its last segment. Generic aliases, glob imports, cfg-dependent paths and macro-generated aliases are outside this resolution scope. `xtask`, `tools/arch-lint`, `tools/fsl-probability-check` and `fsl-hybrid-reference` remain in scope. An aggregate is reported whether or not it has an explicit `Drop` implementation, because its fields are dropped after `Drop::drop` returns. It reports findings in stable sorted order. Each finding's stable identity is `(kind, item_path, workspace-relative source path)`; its one-based source line is a reported location. A duplicate candidate identity, a finding absent from the checked-in allowlist, an allowlist entry that matches no finding, a duplicate or malformed allowlist entry, or a source file that cannot be parsed fails the gate. Each matching allowlist entry contains exactly one reason code from `depth_guard`, `structurally_bounded_input`, `tail_or_iterative_equivalent` or `test_only`, and non-empty machine-shaped evidence using `guard:<IDENT>`, `bound:<IDENT-or-number>`, `iterative:<helper-path>` or `test_only:<path-or-policy>` respectively. Evidence must name the concrete guard, numeric/structural input bound, iterative helper or test-only path/policy; prose rationale is rejected. Invalid reason codes, mismatched evidence tags, free-form justification fields, or empty evidence are malformed entries. A justified iterative `Drop` implementation does not suppress its finding. Fixtures prove detection of direct recursion through a bare call, `self` method call and `Self::` call; recursive struct and enum paths using the named owning containers both directly and through the resolved aliases; and exclusion of recursive code under test-only modules, fuzz targets, listed test-only members, root fixture workspace members and generated/vendor paths. A deliberate unlisted fixture finding fails; a reason code with correctly tagged concrete evidence admits a justified fixture finding; removing a formerly matched finding while retaining its entry fails. The scan makes no claim to find mutual or dynamically dispatched function recursion, macro-generated recursion, or recursion implemented in another crate. | Test |
| FR-356-AC-9 | `fsl-forms::Expression::fold` calls its callback once for every arena node in ascending `ExprId` order, with the callback's child-result slice aligned to `ExprNode::children()` order, and returns the root node's callback result. The callback returns a cloneable result (`T: Clone`). A branching and variadic expression proves that each child result occupies its declared child position. Folding a 100,000-deep expression on a thread with a 512 KiB stack completes and returns the expected root result. The callback used for this check is non-recursive; the fold makes no stack-safety guarantee for callback code. `ExpressionBuilder` rejects child IDs that are repeated in one parent or already claimed by another parent, so a valid expression does not share child IDs. | Test |

Until ADR-030 slice 1 deletes the S2 forms and S3 checker depth caps, a
fuzz input nested deeper than either cap ends in that cap's limit outcome,
so it does not yet reach the walks past it. AC-5 and the call-site half of
AC-6 (TC-902) wait on the walks that later slices move onto the toolkit.

## Dependencies

- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  D-1 items 2, 3, 6 and 7, and D-6.
- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §6.1 layer W and FB-05's shared-leaf class.
- [FR-256](FR-256-parse-source-at-any-nesting-depth.md) and
  [FR-258](FR-258-check-and-lower-expressions-at-any-depth.md): the parser
  and the checker whose walks run on the toolkit.

## References

- FSpec FR-460, the ecosystem depth rule.
- The qualified core: ADR-029 CB-2, Linear QSL-390.
- Linear QSL-381.
