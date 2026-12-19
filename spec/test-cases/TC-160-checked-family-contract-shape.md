---
id: TC-160
title: "Every family implements the six-part checked contract with no bypass"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: verifies
---
# TC-160: Every family implements the six-part checked contract with no bypass

## Description

Verify that the shared checked-family contract's two separately-omittable
parts (checked input, requirements) each fail to compile
when omitted, that identity is content-addressed and occurrence keys are
distinct from identity (verifying identity and provenance behaviorally,
since neither is a separate trait item to omit), that the typing context has
no side door, that requirements are a pure function of a checked node, that
a reached limit is distinct from both a refusal and `Incomplete`, that
`Incomplete` is returned only by `evaluate`, never by `check` or the S4 v2
emitter, that the node limit is the proximate cause of a nested form's
stop (not the form's depth or the host's available stack), that the S4 v2 emitter is
all-or-nothing over the nodes a node names, and that every evaluation hook reads only checked input.
The `Relation` half of FR-062-AC-6 (no `Relation` hook and no `Relation`
S6a input) is verified by TC-385.
Scope: FR-062-AC-1 through FR-062-AC-7, FR-062-AC-9, FR-062-AC-13 and
FR-062-AC-15, and
FR-057-AC-10's value-function row.

## Test Procedure

1. Compile a minimal family implementation against the contract that in turn
   omits, one at a time: the checked-input (typing context) parameter type
   on `check`; the `requirements` method. Confirm each omission fails to
   compile, and that the complete implementation compiles. These are the
   `compile_fail` doctests, and the control doctest, on `FamilyContract`
   (`fsl-semantics/src/family/contract.rs`). `evaluate` is a member of the
   crate-private `ReferenceEvaluation`, which no external family can name,
   so its omission is not a case. Identity and provenance are not tested this way: they are
   properties of the `Checked` node type and the package's source map, not
   separate trait items, and are instead exercised by steps 2 and 3 below.
2. Parse two structurally identical forms into the same package and check
   both; also arrange for the same node to occur twice in the source (for
   example, a repeated identical sub-expression). Read the identity of each
   checked node and the occurrence keys the source map assigns.
3. Reorder the two source occurrences from step 2 and re-check; compare
   identities and ordinals before and after.
4. Construct two typing contexts from the same resolved declarations. In one,
   mutate only its stage-local checking budget, diagnostic sink and scope
   stack while checking a form; check the same form through the other,
   unmutated, context. Compare the two checked outputs and the mutated
   context's own observable state.
   A per-check counter held by the scope (`fsl_foundation::tally::Tally`) is
   allowed (FR-062-AC-3); the scan still flags `static mut`, `thread_local!`,
   `lazy_static!` and the banned type names, and flags no `Tally`.
5. Call the pure requirements function on the checked function
   declaration `b and c` over Boolean parameters, and on the one whose body
   is `x + y` over `Int[0, 9]` parameters. Call it twice on the same checked
   declaration.
6. Configure the S3 work budget small enough that checking a form reaches it;
   check the form and inspect the returned outcome's variant, confirming it
   is a `Limit` outcome, not `Incomplete` and not a refusal. Separately, run
   a family's `evaluate` hook on a checked node with a caller-provided
   evaluation bound small enough to stop mid-evaluation; confirm its common
   stop record identifies the setting, bound and needed amount. Run `check`
   and `fsl_package::emit` across each stage's fixture set and confirm
   neither returns `Incomplete`.
7. Construct a fixture of N expression nodes nested N deep (for example,
   `not` applied N - 1 times to `true`). Check it with the `CheckingLimits`
   node limit configured to N - 1. Check the identical fixture again with
   the limit configured to N, one greater and nothing else changed.
8. Build a checked package holding an enum `Foreign` owned by the definition
   `example-model`, which the package's lock does not select, and two
   functions: `area(value: Foreign): Boolean { value = Foreign::Ready }` and
   `keep(): Boolean { true }`. Emit it with `emit` and read the bytes
   back through FSL's I2 read. Emit the same package again through
   `emit` with a region conversion that places no occurrence.
9. Check every family's evaluation hook for display-string reads. A
   "display string" is rendered text (`Display` or `Debug` output,
   diagnostic text, source spelling); a declared name carried on a checked
   node is checked input. (a) Scan the shipped dependencies and the
   evaluator's source for a path to source text or a call that renders text
   or reads a string-shaped accessor of the checked package. (b) Rename
   every declared name in one package and evaluate it before and after,
   completed and stopped at the same caller bound.
10. Check each unit RR-1 to RR-17 of FR-062 "Requirement records of a
    value function" and read `CheckedGraph::requirements`, and for RR-5
    also `CheckedPackage::graph().requirements()`. Check RR-5 a second
    time. For RR-15, also check the unit with its two `let` operands
    swapped. Also check `if flag then 0 else if n >= 0 then n + 1 else 0`,
    `n < 0 or n - 1 >= 0` and `n > 0 implies n - 1 >= 0` over
    `n: Integer, flag: Boolean`; `size(filter(v in s: v > 0)) + 1` over
    `s: Sequence<Integer>[0, 5]`; and a `fold`, a `reduce` and a `flatMap`
    whose step reads its binders.
11. Over RR-8's lowered graph and hand-built occurrence maps, key: a claim
    site whose location holds its application's `expression` occurrence; a
    site whose application has only a `generated` occurrence there; a site
    at a location holding no occurrence; no claim, beside a scalar
    application occurrence in a function body; and two sites of the one `+`
    node at two locations, in both claim orders.
12. For conversion-context keying, provide hand-built checked sites and
    occurrence maps with the expected `OccurrenceKey`s fixed in the fixture
    before calling `key_claims`: (a) `SiteBound::Own` and no direct narrow;
    (b) `SiteBound::Narrowed` with exactly one typed narrow application whose
    sole reference targets the scalar application; (c) `SiteBound::Narrowed`
    with no direct match, while an unrelated narrow is present; (d)
    `SiteBound::Narrowed` with two narrow applications whose sole references
    both target that scalar application; and (e) a nested direct/outer case
    where the inner narrow references the scalar application and the outer
    narrow references the inner narrow. Give each narrow a distinct,
    independently specified occurrence key.
13. Read `RequirementRecord::extent_roots()` for each record FR-062-AC-15
    names: RR-3, RR-7, RR-8, RR-11 and RR-14, the `u` unit
    `10 mod x` over `x, y: Int[0, 9]`, step 10's `size` unit, and a state
    clause's `operation-contract` record.

## Expected Results

- Step 1: each of the two omissions fails to compile (`E0050`, `E0046`) and
  the control compiles; no partial implementation is accepted.
- Steps 2 and 3: the two structurally identical forms mint one shared
  identity; the two occurrences of one node get distinct occurrence keys
  (identity, role, ordinal) that differ only in ordinal after reordering, and
  the shared identity is unchanged by the reorder.
- Step 4: the two checked outputs are identical; only the stage-local checking budget, diagnostic
  sink and scope stack mutations are observable, and the unmutated context
  shows none of them.
- Step 5: `b and c` yields no `Requirements` value; `x + y` yields exactly
  one, `value-validity`, at its `+` application, equal across both calls.
- Step 6: the reached-limit check returns a `Limit` outcome naming the
  S3 work-budget kind, distinct in type from a checked node, a refusal and
  `Incomplete`; the bounded `evaluate` call stops with its common stop record;
  `check` and `emit` return `Incomplete` in no observed case.
- Step 7: with the limit at N - 1, `check` returns a `Limit` outcome naming
  the node-count limit, bound N - 1, count N and setting `s3.nodes`; with
  the limit at N on the identical fixture, `check` checks it. Varying only
  the limit by one flips the result, showing the limit value, not the
  fixture's depth, is the proximate cause.
- Step 8: the `Foreign` enum is omitted with `UnlockedOwner`; the enum member
  and every node that names an omitted node, through `area`'s declaration,
  are omitted with `NamesOmittedNode`. `keep` and its body are written; the I2
  read is Verified and exports `keep` and not `area`. Emitting the same
  checked package with no placeable occurrence returns
  `EmitRefusal::UnlocatedOccurrence` and no bytes.
- Step 9: (a) the scan finds no such path or call, and flags each forbidden
  form in a synthetic violating source; (b) the outcome and loss count are
  unchanged by the renaming, showing no display string was
  read to decide the result.
- Step 10: each unit's map holds exactly the records FR-062's fixture
  table lists for it and no other. Every record is `value-validity` and
  keyed by its application node's `expression` occurrence at its own site,
  with the listed extent, result bound (as its type node) and path
  condition (each guard as its node's occurrence key and required
  outcome). In particular: RR-2 has no record at the narrow; RR-10 has no
  record; RR-12's `+` is `Unbounded` at `n` with guard `n >= 0 and n < 10`
  true; RR-13's `/` has guard `y != 0` true; RR-14's roots are keyed by
  the binder `v`, not by `s`; RR-17's one record is at the body's
  occurrence, not the measure's. Where one node has two records (RR-5,
  RR-15, RR-16), the keys differ only in ordinal in source order, and each
  record carries its own occurrence's extent, result bound, direct
  conversion context and guards: in RR-16, each narrow occurrence key is
  distinct even though the `+` node key is shared; in RR-15 the `Bounded`
  extent is at the `t * 2` occurrence inside the
  `x + 1` binding and the `Unbounded` one inside the `n + 1` binding, in
  both orders of the operands; in RR-16 `Int[0, 10]` is at ordinal 0 and
  `Int[0, 20]` at ordinal 1. RR-5's second check gives an equal map, and
  `CheckedPackage::graph().requirements()` equals the S3 map. In the
  guard units, `n >= 0` has guard `flag` false and `n + 1` has guards
  `flag` false then `n >= 0` true; each application right of `or` has
  guard `n < 0` false, and right of `implies` guard `n > 0` true. The
  `size` unit's `>` is unbounded at `v`, and its `+` only at `s`'s
  element. The `fold` and `reduce` steps are unbounded at both the
  accumulator and the element, and the `flatMap` step at its binders.
- Step 11: the paired site keys to its occurrence; the `generated`-only
  site, the site with no occurrence and the unclaimed application each
  return `KeyFault::UnkeyableRequirements` rather than an omission from the
  map; the two sites of one node key to that node's two occurrences by
  location, differing only in ordinal, whichever order the claims come
  in.
- Step 12: (a) the `SiteBound::Own` record carries no conversion context;
  (b) the narrowed record carries exactly the independently specified key of
  the sole narrow that directly references its scalar application; (c) zero
  direct matches and (d) two direct matches each return the typed
  `KeyFault::UnkeyableRequirements` and produce no checked package; (e) the
  context is the independently specified inner-narrow key, not the outer
  narrow key. The outer narrow is excluded because it references the inner
  node rather than the scalar application. The expected key is fixed before
  keying, not derived by reusing the production selection logic.
- Step 13: each set is the one FR-062-AC-15 states: RR-3 `{x, y}` with a
  `Bounded` extent; RR-7 `{x}`; RR-8 empty; RR-11's `integer.le` `{n}`;
  RR-14 `{v}` for both records; `u`'s `mod` `{x}`; the `size` unit's `>`
  `{v}` and `+` `{s}`; the `operation-contract` record empty. Each root is
  the `WireNodeId` of its parameter or binder node.
