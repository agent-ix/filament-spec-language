---
id: TC-1048
title: "reaches over a relationship extent decides closure and bounded outcomes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-365
    type: verifies
---
# TC-1048: reaches over a relationship extent decides closure and bounded outcomes

## Description

Verify the Boolean for each graph shape and where incomplete, dangling and
undecidable outcomes occur under finite search and storage bounds. Scope:
FR-365-AC-7 to FR-365-AC-12.

Catches zero-length reachability, first-edge-only traversal, loops on cycles,
answering `true` from an incomplete extent, treating a dangling neighbour as
an absent edge, and comparing neighbour count with a bound.

## Test Procedure

Use TC-1046's fixture **R**, relationship `Order/next` (forward role `next`)
and TC-1033's way of building extents; every extent is complete unless a row
says otherwise. Objects `o1` to `o5` are distinct `Order` objects; `o4` and
`o5` have equal field values. A reachability is written `reaches(x, y)` with
role `next` unless stated. Rows 20 and 21 build their extents through the
model-layer entry, which makes no closure check. Tag the tests
`#[trace("TC-1048", "FR-365-AC-n")]`.

Base extent **chain**: `o1`-`o2`, `o2`-`o3` (a link is source-target).

| # | Input | Expected |
| --- | --- | --- |
| 1 | **chain**; `reaches(o1, o3)` | `true` |
| 2 | **chain**; `reaches(o3, o1)`; `reaches(o1, o1)` | `false` for both: reachability is positive-length |
| 3 | isolated `o4`; `reaches(o4, o4)`; `reaches(o4, o5)` | `false` for both: equal-valued objects are distinct |
| 4 | self-loop `o4`-`o4`; `reaches(o4, o4)` | `true` |
| 5 | cycle `o1`-`o2`, `o2`-`o1`; `reaches(o1, o1)` | `true` |
| 6 | cycle `o1`-`o2`, `o2`-`o1` and isolated `o3`; `reaches(o1, o3)` | `false` |
| 7 | a complete extent with no link; `reaches(o1, o2)` | `false` |
| 8 | **chain** with `r1` (a `Rush`) in place of `o1`: `r1`-`o2`; `reaches(r1, o2)` | `true`: a subtype start navigates the base-typed relationship |
| 9 | variant **bag** (both ends `unique: false`): repeated `o1`-`o2` links and `o2`-`o3`; then repeated links alone and `reaches(o1, o5)` | `true`, then `false`; repeated links are distinct occurrences and expand a destination once |
| 10 | **bidirectional** `Order/link` extent `o1`-`o2`, `o2`-`o3`; traverse `incoming` and `outgoing` from `o3` to `o1` | `true` for `incoming`; `false` for `outgoing` |
| 11 | row 1 with graph-search visit bound at 5, then 4 | `true` at 5; then a `search-limit` stop naming the visit setting, bound 4 and needed count 5; no Boolean |
| 12 | row 1 with `evaluation.live_occurrences` 2, then 3 over the same checked package and observations | At 2, a `live-frames` stop naming `evaluation.live_occurrences`, bound 2 and exact needed count 3, with no Boolean. The evaluator holds one root frame and two bound reference values. At 3, `true`. |
| 13 | row 1 with retained graph storage at its exact byte requirement, then one byte below | `true` at the exact bound; then a `storage-limit` stop naming setting, bound and needed bytes |
| 14 | row 1 with graph-search visit bound 0 | `search-limit` stop before the start is discovered; no Boolean |
| 15 | row 1 twice, then row 11's insufficient-bound run, then row 1 again; compare the observation with a clone taken before | complete runs return equal results; the observation is unchanged and the stopped run does not change the later result |
| 16 | **chain** with an incomplete extent, then an unlisted extent, then an incomplete extent holding only `o1`-`o2` | each returns `incomplete_population`/`incomplete-scope`; a known link does not answer `true` |
| 17 | three outgoing links despite target end `{0,1}`, then an extent with no links despite `{1,1}` | `false` for both; no `cardinality_out_of_bound` or `below-minimum` refusal |
| 18 | precondition and postcondition of `reroute` with `self`=`o1`, `target`=`o2`, pre extent `o1`-`o2`, post extent empty | `true` for pre; `false` for post |
| 19 | `Order/next` holds no link; `Order/link` holds `o1`-`o3`; field `trail` of `o1` names `o3`; query role `next` | `false`: only the named relationship extent is read |
| 20 | model-layer extent `o1`-`o2`, `o2`-dangling `d9` in a closed complete manifest; query target `o3`, then `d9` | both refuse `dangling_reference`/`absent-target-in-complete-population` at `d9`; it is not matched as a target |
| 21 | model-layer extent with missing `Rush` `s9`, then missing `Rush` `s1` and missing `Order` `d2` in reference-key order | `incomplete_population`/`incomplete-scope` for `s9`, then `dangling_reference` for first absent neighbour `d2` |
| 22 | query from missing `Order` `d9` with complete manifest; from missing `Rush` `s9` under variant **spare** | `dangling_reference` for `d9`; `incomplete_population`/`incomplete-scope` for `s9` |
| 23 | every functional graph on one, two and three objects, then the same graphs as `Order/link` read through `incoming` | for every ordered pair, the Boolean equals independently authored one-or-more-edge closure; renaming identities changes no result |

## Expected Results

Reachability is the least relation closed under one link and composition of
links in the named relationship extent and clause observation, never
zero-length. Sufficient search and storage bounds complete; insufficient
bounds stop without a Boolean. An unlisted or incomplete extent is incomplete,
never `false`; a dangling neighbour refuses and an undecidable one is
incomplete. No neighbour count is compared with a declaration bound, and a
read changes neither the observation nor a later result.
