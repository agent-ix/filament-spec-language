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
9. **Iterative drop.** A recursive owned type of the core SHALL drop its
   nested values from an explicit heap stack, so dropping a value of any
   depth uses a small fixed native stack: through
   `fsl_foundation::walk::drop_children` when it holds its children by
   value or in a `Box` or `Vec`, and through
   `fsl_foundation::walk::drop_owned` when it holds them in an `Arc`.
10. **Deep tests on the fsl-analyze entry points.** Nine routes take a deep
    input and each SHALL have a test that runs it through its public entry
    point on a thread with a 512 KiB stack, under limits raised to fit. Four
    routes take a deep input that the checker produces and run 100,000 deep:
    monitor generation (`spec_from_plan`), the exact finite-horizon decision
    (`decide_bounded_event`), the recording check (`assess_recording`) and
    the statistical idle-clock route (`monotone`). The certificate checker
    half of AC-5 also runs 100,000 deep, through
    `check_refinement_smt_proof` (`stack_safe_smt_proof_deep`): the recursive
    Alethe body overflows at 125, 150 and 200 levels and passes at 100, and
    the recursive reader refuses at 512 levels as Malformed, so the old code
    is not run at 100,000. Four routes run at a lower depth that their test
    states with the cost that sets it, each past what the recursive code
    survives on the same stack:
    - the analysis request, `stack_safe_analysis_request_deep`: 1,000 links
      through `fsl_analyze::analyze::analyze` with a hybrid process exchange;
      building the chain costs quadratic work, and the recursive code
      overflowed at 1,500 and at 1,000 links in
      `fsl_package::emit::collect_dependency_model_selections`;
    - the statistical window, `stack_safe_window_deep`: depth 200 through
      `check_statistical`; reading the formula costs super-linear work (a
      100,000-deep run took over 9 minutes); the overflow evidence is not
      from the parent commit but from current code with the recursive
      bodies swapped in, which overflows at 60 to 2,000 levels and passes at
      20;
    - the operation-contract simulation,
      `stack_safe_operation_contract_deep`: depth 400 through
      `fsl_command::command::analyze_with_providers`; memory grows
      super-linearly in the whole run (10,000 levels ran out of memory at
      14 GiB), and the parent overflows at 100 to 1,000 levels and passes at
      50. On current code some depths below about 350 levels end in a
      `resource_exhausted` refusal, a limit outcome that does not reach the
      walk; the cause of that refusal was not investigated, and 400 is the
      shallowest depth measured to overflow the parent and to return the
      classification the test asserts;
    - zone-check liveness fairness numbering (`numbered`, `lacks_only`),
      `stack_safe_zone_live_deep`: 200 strong-fairness levels through
      `zone_search::claim`, certificate nesting 201; cost grows about cubic
      in the levels, and the overflow evidence is not from the parent
      commit but from current code with the recursive bodies swapped in,
      which overflow at 175, 200 and 300 levels and pass at 100 to 150.

    A route whose cost is super-linear in a dependency of the walk or in the
    route's own algorithm MAY use a lower depth that the test states together
    with where that cost lies, if that depth overflows the same stack on the
    parent commit of the change that made the walk iterative, or, where the
    test says so, on current code with the recursive bodies swapped back in.
    Each test returns its result after its walk has descended the whole
    input. Four walks have no public route that reaches them at a depth that
    matters, and run on the toolkit with in-module tests on a 512 KiB stack
    instead:
    - the zone check's `RegionWalk::regions`: its depth is two diagonals per
      pair of tasks' deadline clocks, the recursive body overflows at 250 to
      300 diagonals (about 1.9 KiB per frame), which needs 9 or more tasks,
      and `explore_task_symbolic` on 3 to 6 tasks did not finish in 120 s
      each, so no feasible run reaches it;
    - the exact digital route (`window_shape` and the window readers): a
      window formula deeper than about 10 levels is stopped at
      `ExactProbMaxClocks` by default, and with limits raised the run is
      killed for memory at about 14.8 GiB, and `each_ordering` enumerates
      N! orderings;
    - the liveness components in `model_check/liveness/component.rs`: cost
      grows about N^3 in the fair operations, and with the pre-iterative code
      swapped in no depth up to 1,200 overflowed (1,200 took 355 s).

    The call-site half of AC-6 is not a walk and has nothing to test:
    `maybe_grow` has no call site outside `fsl-walk-grow`.

    The `fsl-eval` read routes `navigated` and `located` and the
    `post_targets` guard `always_defined` have source-backed tests through
    `TimedSystem::steps`, with node-visit counters that require descent
    through the chain. The record fixture uses a discrete record: `pre` of
    a clock-bearing record is refused as a clock read outside a constraint.
    Every granted collection field is pinned before other conjuncts, so
    the step does not enumerate its unconstrained domain. This resolves the
    earlier fixture slowness; it was not an engine hang.

    `reads_witnessed` and `step_value::decode` with `decodable_argument`
    have no public route past one `Option` layer: documents cannot nest
    `Option` types and the attempted nested spellings are refused at
    `admit_unit`. Their in-module tests instead run on a 512 KiB stack.
    `reads_witnessed` and `located` traverse 100,000 `Value` nodes, including
    witnessed and unwitnessed attributes and a non-attribute leaf; `located`
    reconstructs the complete option path. `decode` descends 100,000 option
    wrappers to a malformed scalar and returns `None`. Its successful
    reconstruction test also has 100,000 present layers: the decoder checks
    the first reconstructed option, then builds each enclosing option from
    the already-established declared type suffix. It does not repeat a
    structural type comparison over every suffix.

    AC-5's prove path proper and the closure, component, zone and hybrid
    certificate checkers each have a source-backed fixture with 100,000
    nested Boolean negations inside a `holds` atom, on the same small stack.
    The checked atom retains every negation, and the model routes use real
    source-backed letters to evaluate it; the hybrid route expands its checked
    atom term. The temporal skeleton stays shallow: temporal occurrence
    indexing stores each full operand path, requiring quadratic storage for
    a nested temporal formula, and certificate formula shapes have a fixed
    65,536-occurrence bound. These fixtures do not qualify a 100,000-node
    temporal skeleton through those path representations.
11. **Converted walks keep their behaviour.** A walk of `fsl-eval`,
    `fsl-analyze` or `fsl-semantics` over an input-sized structure that runs
    on `fsl_foundation::walk`, an explicit heap stack or a loop in place of
    native recursion SHALL return what the recursive body it replaced
    returned, refuse where that body refused, and make its side effects
    (evaluator calls, reads, charges and cancel polls) in the same order. It
    SHALL run on a thread with a 512 KiB stack over an input 100,000 deep,
    or as deep as the walk's own super-linear work allows where its test
    states that work. The fsl-eval walks named after the acceptance
    criteria (`located`, `navigated`, `post_targets`, `reads_witnessed` and
    `step_value::decode`) are included. The source-backed post-route tests
    compare complete successor records with the recursive chain bodies;
    in-module tests compare the otherwise unrepresentable option chains.
    The digital guard's `constraints_of` walk compares nested families with
    its recursive pre-order and traverses 100,000 nested families on the
    same small stack.

12. **Recursion inventory.** The arch-lint scanner SHALL report syntactic
    production recursion candidates in stable order when invoked as
    `arch-lint recursion-scan --fsl <workspace>`,
    including direct function recursion, statically resolved mutual call
    cycles, and named aggregate ownership cycles through `Box`, `Vec`,
    `Option` and `Arc`. An explicit `Drop` does not suppress an ownership
    finding. The scanner SHALL compare candidates to a checked-in allowlist
    with a concrete, typed reason for each permitted candidate, failing on
    unknown candidates, stale or duplicate entries, malformed evidence and
    source parse failures. The inventory is a syntactic guard, not a proof
    about dynamic dispatch, macros or external crate bodies. Syn's parser,
    default Visit delegation and generated Drop are outside the scanner's
    stack-safety scope; its own directory and use-tree walks use
    `arch_lint::walk`.
13. **Expression fold.** `fsl-forms::Expression::fold` SHALL visit every
    arena node once in ascending `ExprId` order and return the root result.
    Its callback receives the node and its children's cloneable results in
    `ExprNode::children()` order. The traversal SHALL complete for a
    100,000-deep expression on a 512 KiB stack. Callback code and dropping
    callback results remain the caller's stack-safety responsibility.
14. **Native owned operations.** When a native compiler, evaluator or
    certificate route traverses a recursive FSL-owned value, FSL SHALL run
    its owned-operation traversal from an explicit heap stack or a loop.
    This covers the existing `Clone`, equality, `Hash`, `Debug`, destruction,
    refusal delegation and native identity/certificate byte projections of
    recursive identities, terms, formulas, model/domain values, component
    refinements and refusal wrappers. The operation SHALL preserve its
    existing result, field and child order, short circuit, hash event order,
    formatting contract, errors and native bytes. A generic payload's own
    operations remain the payload owner's responsibility. This item does
    not require arbitrary-depth generic `Serialize` or `Deserialize`, change
    ADR-030's fixed-depth Serde boundary, extend the replay contract, or
    enable the recursion gate.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-356-AC-1 | arch-lint's direction check admits an IR, RT or CG edge to `filament-walk`, sourced from `agent-ix/filament-walk`, and refuses one to any `fsl-*` crate other than CG's normal edges to `fsl-replay` and `fsl-package` (FB-05). The crate's own `no_std` build, features and dependency tree are AC-1 of `agent-ix/filament-walk` FR-356. | Test (`tools/arch-lint`: `tc_arch_lint_metadata_009`, `tc_arch_lint_direction_004`) |
| FR-356-AC-5 | Each public entry point of the qualified core (the S0 to S4 checker, the prove path and the certificate checkers) has a test that runs a 100,000-deep input through it on a thread with a 512 KiB stack, under limits raised to fit, and returns its result. No crate in the core depends on `stacker` or on `fsl-walk-grow`, either in its own `cargo tree` or in the resolved workspace build, and arch-lint's direction check refuses a core crate's edge to `fsl-walk-grow`. The certificate checker half includes `check_refinement_smt_proof`, closure, component, zone and hybrid certificates, and the prove path has a source-backed provider fixture, each at 100,000 levels (Behavior 10). | Test (TC-902) |
| FR-356-AC-6 | `fsl-walk-grow`'s `maybe_grow` called on a 100,000-deep native recursion completes on a thread with a 512 KiB stack, and is a plain call of its closure under `cfg(kani)`. Each call site of `maybe_grow` outside the core has a test driving a 100,000-deep recursion through it on a thread with a 512 KiB stack (there is none today), and no code outside `maybe_grow` calls `stacker`. | Test (TC-902) |
| FR-356-AC-7 | The deep-input fuzz target generates sources nested from 1 to 100,000 levels deep and drives each through the S1 parser and the S3 checker. A run of 10,000 inputs ends with every input returning a result or a stated limit outcome, and no panic, abort or stack overflow. | Test (TC-903) |
| FR-356-AC-8 | `fsl_foundation::walk::drop_children` and `drop_owned` drop a value whose nesting is 1,000,000 deep, on a thread with a 512 KiB stack, and drop every nested value exactly once; `drop_owned` keeps a link another owner still holds. The type form of `fsl-forms` (children in a `Vec`) drops through `drop_children` at that depth on the same stack. The recursive owned types of `fsl-semantics` drop on the same stack at the depth their test states: `ConvexPart`, `QuantifiedFamily`, `PartDraft`, `Written`, `Known`, `HybridTerm` and `HybridFormula` at 100,000 levels; the other types (the cause enums, `StateGraphCause`, `CheckedPredicate`, `Statement`, `MemberTerm`, `ModelIndex` and `PopulationBinding`) at 1,000,000 levels. Each drops through `drop_children` (children by value, in a `Box` or in a `Vec`) or `drop_owned` (children in an `Arc`: `ModelIndex`), or, for the refusal cause enums, carries the `Edge<T>` edge whose `Drop` drains its payload from a heap stack. | Test (TC-902) |
| FR-356-AC-9 | Each route FR-356 Behavior 10 lists has a test that runs a deep input through its public entry point on a thread with a 512 KiB stack, under limits raised to fit, and returns its result after its walk has descended the whole input, at the depth Behavior 10 states for it: 100,000 for monitor generation, the exact finite-horizon decision, the recording check, the statistical idle-clock route and the SMT certificate checker (AC-5's certificate half); 1,000 links for the analysis request, 200 for the statistical window, 400 for the operation-contract simulation and 200 strong-fairness levels for the zone-check liveness numbering. A route whose cost is super-linear in a dependency of the walk or in the route's own algorithm, and not in the walk this Block converts, may use a lower depth that the test states together with where that cost lies, provided the depth is past what the recursive code survives on the same stack: the test, run on the parent commit of the change that made the walk iterative, overflows that stack at that depth, or, where the test states it, the same test on current code with the recursive bodies swapped back in does (the statistical window and the zone-check liveness numbering). A limit outcome is not a pass. | Test (TC-902) |
| FR-356-AC-10 | A walk in `fsl-command`, `fsl-string-edge`, `tools/arch-lint` or `xtask` over a JSON value, a checked term, a formula or TL node arena, a refusal chain, a Rust syntax tree built directly, a token stream, a module, alias or re-export graph, or a directory tree runs on `filament-walk` (or, for a linear chain, a loop with no pending list). On a thread with a 512 KiB stack, a 100,000-deep input (2,000 levels for module-file trees) returns the expected value TC-3246 states for it. A directory tree, as deep as its path allows (its level count derived from the host's `PATH_MAX`, 1,024 bytes on macOS, iOS and the BSDs and 4,096 elsewhere, less the temporary directory's measured length and a 64-byte margin; fewer than 300 levels fails the test), returns its expected value on a stack of 42 bytes per level, rounded up to 16 KiB and at most 64 KiB. Out of scope: syn's own recursion (its parser, the `syn::visit` default traversal and its derived `Drop`, `Clone` and `Debug`). The shared walks keep the behaviour of the copies they replace: the directory walk lists files in path order, lists a symbolic link without following it and names a path it cannot read; the meta-list split reads exactly the members syn's `parse_terminated` reads and fails where it fails; and a module walk refuses a `#[path]` cycle at the declaration that closes it, naming that file. | Test (TC-3246, TC-3247) |
| FR-356-AC-11 | Each walk of FR-356 Behavior 11 has a test that compares it on generated inputs with the recursive body it replaced, kept as a test oracle: the same result, the same refusal and the same order of the side effects the walk makes. Each also has a test that runs it on a thread with a 512 KiB stack over an input 100,000 deep, or at a lower depth that the test states together with the super-linear cost that sets it, and returns its result. | Test (TC-902) |
| FR-356-AC-12 | The scanner reports direct functions, statically resolved call cycles and recursive owning types, including cycles through non-generic aliases and explicit in-crate use renames. Call resolution covers same-module bare free calls, `self`/`Self` method calls, and explicit `crate`, `self`, `super` and module-relative paths to local functions; lexical value bindings suppress bare calls. Dynamic dispatch, generic alias expansion, glob imports, cfg-dependent resolution and macro bodies are out of scope. Test-only modules and functions, test/fuzz/fixture/generated/vendor paths and the test-only workspace members listed in TC-3301 are excluded. Each finding has a stable kind, item path and workspace-relative source path, plus a one-based line. Unknown candidates, duplicate identities, stale or duplicate allowances, unparseable Rust or JSON, unknown allowance fields, invalid reason codes and mismatched or empty typed evidence fail. The allowed reason codes are `depth_guard`, `structurally_bounded_input`, `tail_or_iterative_equivalent` and `test_only`, with evidence prefixed `guard:`, `bound:`, `iterative:` and `test_only:` respectively and naming the concrete guard, bound, helper or policy. | Test |
| FR-356-AC-13 | An expression fold visits IDs in exact ascending order, preserves branching and variadic child-result order, and returns the root result. A non-recursive callback folds a 100,000-deep expression on a thread with a 512 KiB stack to its expected node count. The existing expression builder refuses shared child IDs, so every node occurs once in its parent's child positions. | Test |
| FR-356-AC-14 | Each converted native owned-operation family of Behavior 14 compares generated shallow values with the prior operation or derived form: the same result, child and payload-operation order, equality short circuit, hash event sequence, supported plain/alternate/debug-hex formatting and error propagation, and native byte projection. Its actual owning type traverses and normally releases a 100,000-deep value on a 512 KiB stack; a lower depth is permitted only with the test's stated super-linear cost and scoped-parent failure evidence. A deep formatting test may use the compact form when indentation has quadratic output size; shallow controls still compare every supported formatting mode. Shared owners that survive the traversal remain valid and are released normally by their final owner. Generic payload callbacks are bounded by the test fixture; the test makes no arbitrary-depth generic Serde claim. | Test |

Until ADR-030 slice 1 deletes the S2 forms and S3 checker depth caps, a
fuzz input nested deeper than either cap ends in that cap's limit outcome,
so it does not yet reach the walks past it. The call-site half of AC-6 is
vacuous, since `maybe_grow` has no call site outside `fsl-walk-grow`.

The five fsl-eval walks previously excluded from AC-11 now have recursive
oracle comparisons and small-stack tests, with the public-route limitation
recorded in Behavior 10.
The collection-write `occurrences` walk
has an oracle (`stack_safe_collection_write_matches_recursive`) and a deep
test through the model's step route (1,000 filters, the depth its test
states with the super-linear cost that sets it).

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
