---
id: TC-415
title: "Each checked Value expression lowers to its FR-322 node with its catalogued operation"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: verifies
---
# TC-415: Each checked Value expression lowers to its FR-322 node with its catalogued operation

## Description

Verify the FR-093 lowering: one node per checked expression, shared by equal
content, with each source occurrence recorded; each application's operator,
semantic form, operation identity, member, mode, laws, leaves and arguments
per the lowering table; FR-149 classification of conversions; binder levels;
and the text-leaf list of a structural comparison, recursive composites
included.

This catches a lowering that inlines operands (losing occurrences), a
`result_type` inferred rather than taken from the checked type, a wrong
catalog identity (for example `numeric.convert` for a narrowing), a law
invented from a constant, a `NodeKind` added without a lowering arm, a leaf
walk that runs a recursive composite past its first reentry, and an
optional field's leaf path without `inner`.

Scope: FR-093-AC-1 to FR-093-AC-6, FR-093-AC-8,
FR-093-AC-11, FR-093-AC-14, FR-093-AC-15, FR-093-AC-30, FR-093-AC-31,
FR-093-AC-32, FR-093-AC-51, FR-093-AC-62, FR-093-AC-69,
FR-093-CON-1.

## Test Procedure

Every fixture unit starts with the complete-V1 header and one profile
selection whose alias is `v`, and is checked under owner (`a`, `u`).

1. Check `function t using v(): Boolean pure { if true then true else true }`.
   List the checked graph's nodes, the conditional's arguments and the
   literal's occurrences.
2. Check `both`, `nb` and `h` (FR-092-AC-4, FR-065-AC-8). Read the keys of
   the nodes of `a and b`, `both(a, true)` and `let y = a in y`, and whether
   any node has a `Local` read as its own body.
3. For each row of FR-093's application table, check a fixture function
   whose body holds that checked node. Read its node's `operator`,
   `semantic_form`, `operation`, `result_type` and argument shape, for every
   row except `Attribute`, `AllInstances`, `Lookup`, `Dispatch` and `Pre`.
   Lower the checked `Attribute`, `AllInstances`, `Lookup` and `Dispatch`
   nodes of FR-093-AC-8's fixtures: functions over `p: Population<M::Order>[3]`
   and `r: Reference<M::Order>`, and a clause function holding a dispatched
   call (FSpec FR-151, FSpec TC-196 D06). Read the same members.
4. Check `c1`, `c2`, `c3` and `fm` of FR-093-AC-4, and read their body
   nodes.
5. Check `q` of FR-093-AC-5 and read the levels of `x`, `y` and `z` and the
   `forall` argument list.
6. Check `function te using v(p: Text[0, 8; nfc], r: Text[0, 8; nfc]): Boolean pure { p = r }`
   and read its law.
7. Scan the lowering `match` over `NodeKind` for a `_` arm.
8. Withdrawn: the step read node keys that were digests of preimages (FR-093-AC-10, withdrawn); the step number is not reused.
9. Check structural equality over `R`, `S`, `W`, `Tree2` and `Two` of
   FR-093-AC-11, and structural equality and `contains` over FR-092's
   `List`, and read each operation's `leaves`. Check `eq` of step 8 with a
   node limit that admits every node of its package but not also its two
   leaves.
10. On a spawned thread with a 512 KiB stack, check a function body of the
    longest nested `a and (…)` chain the default S1 limits admit, at the
    default limits. For each of these forms, check it nested 2 deep and
    1,000 deep, with S1 and S3 limits raised to fit the 1,000-deep form:
    `a and (…)`, `(…) and a`, `if a then (…) else false`,
    `if (…) then a else a`, `let bN = a in (…)`, `not (…)`, `g(…)`,
    `(x < x) = (…)`, a guard `if ((…) and x < 1) then a else a`,
    `x + (…)`, `(…) + x`, `-(…)`, `h(x * (…))` narrowed to `Int[0, 9]`, a
    record literal nested in its optional field, an unguarded
    `value(….next)` chain, nested `forall`, `sum<Total>(vN in s: …)`,
    `count<Total>(vN in s: … = 0)`, `fold<Total>(accN, vN in s: …,
    identity: 0)`, `map(vN in …: vN)`, `filter(vN in …: true)`,
    `contains(bs, …)`, `convert<Int[0, 9]>(…)`, a sequence literal
    `gs(sequence[…])`, a tuple literal `tv(T(…))`, and over the FR-094
    `acme/orders` model a `lookup<M::Order>(p, …) absent undefined` chain,
    `deref(…).total` and the clause `….size() >= 0` over that chain,
    `size(allInstances<M::Order>(p)) + (…)`, the clause
    `r.scaled(r.scaled(…)) >= 0` nesting dispatch arguments, and
    `Order.scaled`'s precondition `n + (…) >= 0`, which the dispatch bridge
    renames into `Sub.scaled`'s effective precondition. Check a
    postcondition `pre(…)` over 1,000 nested `a and (…)`, and one over
    1,000 nested `let`s around `pre(a)`.
11. With the alias `Total = Integer` and parameters `a: Boolean`,
    `x: Int[0, 9]`, `s: Sequence<Int[0, 9]>[0, 5]` and
    `o: Option<Int[0, 9]>`, read `v` after each of `let v = x in v`,
    `count<Total>(v in s: v < 5)`, `sum<Total>(v in s: v)`,
    `forall(v in s: v < 5)` and
    `fold<Total>(acc, v in s: acc + v, identity: 0)`, and read `acc` after
    that `fold`. Check each of those forms beside a copy of itself. Lower
    `let v = x in ((let w = x in w) + (let u = x in v + u))`. Check
    `if a then value(o) else 0`, `if a then 0 else value(o)` and
    `if present(o) then value(o) else 0`.
12. Over `x: Int[0, 9]` and `a: Boolean`, check `x + 1`, `1 + x`, `x - 1`,
    `x * 2`, `-5`, `x == 1`, `2 * (x + 1)`, `x > 0` and `a == true`, over
    `x: Integer` check `x == 1` and `1 != x`, and check the function whose
    body is `1`.
13. Lower the converted equalities of FR-093-AC-31, read the convert and
    equality nodes and their argument positions, read each package back
    through IR's v2 reader, and evaluate each equality. Check the guards of
    FR-093-AC-32.
14. Lower the `fma` calls of FR-093-AC-51 over `Float64` and `Float32`, read
    each node's `operator`, identity, law, mode, `result_type` and arguments;
    check the wrong-arity and wrong-width calls.

Tag the tests `#[trace("FR-093-AC-n", "TC-415")]` with the AC each backs.

`PackageDeclarations::check` reports a family's `StageFailure::Limit` as a
`SemanticCheckRefusal` whose cause is `CheckCause::ResourceExhausted` carrying the
stage, kind, bound and actual counter (ADR-013 §7 slice S-5b, FR-096); that
cause's code is always `stage_limit_exceeded` and its cause the limit kind's
(`check/refusal.rs`, `CheckCause::code` and `CheckCause::cause`).
The node-limit step's test (`check/lowering/tests/leaves.rs`) asserts
`stage_limit_exceeded`/`node-count-exceeded` directly.
15. Check `w` of FR-093-AC-62 and `a * b`, and read the accessor's key and
    `Location` for each operation.
16. Under `CheckMode::Linked`, check each equality in FR-093-AC-69. Inspect
    the refusal locus and cause and confirm that no equality or
    `numeric.narrow` node is emitted.

## Expected Results

- Step 1: one literal node and one conditional node, as FR-093-AC-1 states,
  with three literal occurrences, ordinals 0 to 2.
- Step 2: keys E1, E2 and E3; no node for a `Local` read.
- Step 3: each node matches its row, and its `result_type` is the type node
  of the checked node's `value_type`.
- Step 4: `c1` has no convert node; `c2` gives `filament.op.numeric.narrow`
  naming `Int[0, 9]`; `c3` gives `filament.op.numeric.convert`; `fm`'s body
  is one `filament.op.collection.flat_map` node with no map node.
- Step 5: levels 1, 2 and 1; the `forall` arguments are as FR-093-AC-5 gives.
- Step 6: the node carries law `text_profile` with the layer table's
  text-profile `DefinitionRef` and mode `nfc`.
- Step 7: no `_` arm.
- Step 8: withdrawn.
- Step 9: `R` and `S` each give one leaf at `field:t`, `inner`, and `W` one
  at `field:t`; `Tree2` and `Two` give the lists FR-093-AC-11 states;
  `List` gives `[]` for both operations; `eq` under the node limit refuses with
  `stage_limit_exceeded`/`node-count-exceeded`
  at that limit, yielding no node.
- Step 10: the default-limit chain checks. Each form checks at 2 and at
  1,000 deep, except the unguarded `value` chain, which refuses at both
  depths as an unproved presence. The first `pre` refuses as a forbidden
  pre-read, and the second settles as the same form over 2 nested `let`s
  does. No outcome names a depth, and no check aborts.
- Step 11: each read after its binder's body refuses with
  `missing_declaration`/`missing-name` naming the name read. Each form
  beside a copy of itself checks. `v` lowers at level 4, `w` and `u` at
  level 5, and `v + u` reads `v`'s and `u`'s parameter nodes. The two
  unguarded `value(o)` bodies each refuse with
  `undefined_expression`/`unproved-presence` alone; the guarded one checks.
- Step 12: each arithmetic body and each equality over `Integer` holds its integer
  literal as an inline `literal` term of the application's `arguments`,
  typed at the builtin `Integer` node, with no node for the literal; in
  `2 * (x + 1)` each literal is inline in its own application; over
  `x: Int[0, 9]`, `x == 1` compares `x` with a `numeric.narrow`
  application of the literal's node, a `graph_child` operand under
  FR-358 step 6; `x > 0` and `a == true` reference
  their literal nodes; the body `1` gives L6.
- Step 13: each converted equality lowers a convert node and the equality of
  the converted type with the convert node at the converted operand's
  position, each package reads back Verified, and each evaluation equals the
  comparison of the converted values. The conversion guards check.
- Step 14: each `fma` lowers to one `call` node with identity
  `filament.op.ieee.float64.fma` (`float32` for `Float32`), law `ieee_profile`,
  mode `rounding` `nearest-even` and the three arguments in call order; the
  wrong-arity and wrong-width calls refuse `ill_typed`/`type-mismatch` and
  emit no node.
- Step 15: the multiplication's key equals its graph node's id, the two
  `a + b` operations share one key with two `Location`s, and `a * b`'s key
  differs from the others.
- Step 16: each out-of-range literal refuses `undefined_expression`/
    `unproved-range` at the literal with proved `[0,0]` and the peer's
    interval as required; neither a `numeric.narrow` nor equality node is
    emitted, including when the literal is the left operand.
