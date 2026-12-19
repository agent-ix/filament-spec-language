---
id: TC-1034
title: "Navigation reads an extent and decides dangling before cardinality refusals"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-364
    type: verifies
---
# TC-1034: Navigation reads an extent and decides dangling before cardinality refusals

## Description

Verify FR-364's runtime navigation over an observation's relationship extents:
the results, dangling and incomplete outcomes, and cardinality refusals.

Scope: FR-364-AC-3, FR-364-AC-5, FR-364-AC-6, FR-364-AC-7, FR-364-AC-8,
FR-364-AC-9.

Catches a read from the wrong relationship or direction, a dangling target
mistaken for an absent edge, incorrect collection shape, and cardinality
validation before resolution.

## Test Procedure

Use TC-1033's fixture **orders** and its variants. A navigation is written
`navigate(role, r)`: the role names the end nearest the receiver, the receiver
reference is `r`, and the multiplicity bound is the destination end's. The
site is already resolved by checking. Rows 4 and 10 build their extents through
the model-layer entry to include a dangling end or a target population not
held complete; a snapshot refuses those cases at check 8. Extents are complete
unless a row says otherwise. Tag the tests
`#[trace("TC-1034", "FR-364-AC-n")]`.

Base extents: composition `s1`-`p2`, `s1`-`p1`; housing `p1`-`t1`, `p2`-`t1`.

| # | Input | Expected |
| --- | --- | --- |
| 1 | `navigate(parts, s1)` | `Set<Reference<Pump>>[0,3]` equal to `[p1, p2]` in reference-key order |
| 2 | row 1 with collection storage bound equal to its retained bytes, then one byte lower | row 1's result; then a `storage-limit` stop with setting, bound, needed bytes and no value |
| 3 | add `p3`, `p4`; composition `s1`-`p1`, `s1`-`p2`, `s1`-`p3`, `s1`-`p4`; `navigate(parts, s1)` | `cardinality_out_of_bound`/`above-maximum` with bound `[0,3]` and count 4, no value |
| 4 | row 3 with `p4` absent from `Q` (model-layer extent) | `dangling_reference`/`absent-target-in-complete-population` for `p4`, decided before cardinality validation |
| 5 | `navigate(home, p1)`; then `navigate(home, p2)` | `Reference<Tank>` equal to `t1` each time |
| 6 | variant **housing-undirected**; `navigate(pump, t1)`; then with housing extent `p1`-`t1` alone | `cardinality_out_of_bound`/`above-maximum` with bound `[1,1]` and count 2; then `Reference<Pump>` equal to `p1` |
| 7 | `navigate(home, p3)` with no housing instance; variant **min** with composition `s1`-`p1`, `navigate(parts, s1)` | `below-minimum` with bound `[1,1]`, count 0; then `below-minimum` with bound `[2,3]`, count 1 |
| 8 | variant **optional** (housing target end `{0,1}`); `navigate(home, p3)`; then `navigate(home, p1)` | `Option<Reference<Tank>>` `none`; then the present option naming `t1` |
| 9 | incomplete composition containing `s1`-`p1`; unlisted composition extent; complete empty composition extent queried at `s2`; complete empty optional housing extent queried at `p3` | `incomplete_population`/`incomplete-scope` for the first two; empty `Set<Reference<Pump>>[0,3]`; then `none` |
| 10 | model-layer composition `s1`-`p9`, where `p9` is absent and a declared population covering `Pump` is not held complete | `incomplete_population`/`incomplete-scope`, not dangling or cardinality refusal |
| 11 | variant **bag**; composition `s1`-`p1` twice; `navigate(parts, s1)` | `Bag<Reference<Pump>>[0,3]` equal to `[p1, p1]` |
| 12 | row 1 twice; compare the observation with a clone taken before | equal results and an unchanged observation |
| 13 | variant **bag-single** (housing ends `unique: false`, target end `{1,1}`); housing `p1`-`t1` twice; navigate; then target end `{0,1}` | `cardinality_out_of_bound`/`above-maximum`, count 2 and collection type `Bag<Reference<Tank>>` for both bounds |

## Expected Results

Every navigation takes its targets from the named extent in ascending
reference-key order. A dangling target refuses before cardinality validation;
an unlisted or incomplete extent, or a target absent from a population not
held complete, is incomplete rather than empty or dangling. A count outside
the declared bound refuses with the correct direction and no value.
