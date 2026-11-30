---
id: TC-671
title: "EN-1 warns of load-buffering shapes and candidate sets follow the resolved model"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-226
    type: verifies
---
# TC-671: EN-1 warns of load-buffering shapes and candidate sets follow the resolved model

## Description

Verify EN-1's load-buffering warning, EN-1's advertised memory models, and candidate sets by resolved model.

Scope: FR-226-AC-1 through FR-226-AC-6.

## Test Procedure

1. Check the package of branch `t` (`r1 := x (relaxed); y := 1 (relaxed)`)
   with branch `s` (`y := 0 (relaxed); x := 1 (relaxed)`), which makes `x` and
   `y` shared, and run EN-1's pre-check on a request resolved to `ra`. Repeat
   with the load `acquire`, with an `acquire` fence between the two, with a
   same-location load and store, with the load of a location only `t`
   accesses, and with the store to a location only `t` accesses. Run the
   first request resolved to `sc` and to `tso`.
2. Read EN-1's registered provider manifest.
3. Compute the candidate set of a `tso` item over `SB` with EN-1 and an
   `sc`-only test candidate registered, then with the test candidate alone;
   compute the `sc` request's set with it; then register a test candidate
   whose descriptor has no `memory_models` alone (EN-1 not registered) and
   compute the sets of the `sc`, `tso` and `ra` requests over `SB`.

4. Through both source and strict checked-package subjects, run the
   effective-access cases below with identical observations and selected
   domains, recording exact warning transition pairs.
5. Put a relaxed load in an outer branch before a nested parallel, a store
   in one child and a load in its sibling, then a store in the outer branch
   after the join. A separate outer branch makes both locations shared.
6. Convert the settled record through its real terminal conversion and
   outcome JSON writer. Read the shared warning value and mutate it with a
   missing endpoint, an unknown member and a malformed endpoint. Preserve
   the existing cross-check-warning control.

### Effective-access cases

Let F be a declared RMW whose concrete shared post-state preserves its
location, although a branch-local register changes, and W a declared RMW
whose shared post-state changes it. A second branch makes x, y and z
shared. All cases below resolve to `ra` unless stated otherwise.

| Branch fragment | Expected warning pairs |
| --- | --- |
| F(x); Store(y), with F written relaxed, release or absent | exactly (F, Store) |
| F(x); Store(y), with F written acquire, acq_rel or seq_cst | none |
| Load(x, relaxed); F(z); Store(y), with F written relaxed, release or absent | exactly (Load, Store) and (F, Store) |
| Load(x, relaxed); F(z); Store(y), with F written acquire, acq_rel or seq_cst | none |
| W(x, relaxed); Store(y), and Load(x, relaxed); W(y, relaxed) | none |
| Load(x, relaxed); W(z, acquire); Store(y) | exactly (Load, Store) |
| R(x, relaxed); Store(y), with one R identity admitting both unchanged and writing successors | exactly (R, Store) |
| Load(x, relaxed); R(z, acquire); Store(y), with both such R successors | exactly (Load, Store) |
| F(x, relaxed); Store(x), then the positive cases resolved to sc or tso | none |
| Load(x, relaxed); Store(y), with all writers in the other branch disabled by their selected preconditions | none: potential backing does not make x or y shared |

Assert the actual shared pre/post values and effective read ordering;
verify independently that F chooses a read depth, no write slot and adds
no message. Preserve atomic execution of W. Tag each test with the exact
criterion it asserts and `TC-671`.

## Expected Results

- Step 1: under `ra` one `memory.load-buffering-shape` warning naming both
  attempts in the terminal record `warnings`, the record equal to the
  same request settled without the warning; no warning in the other `ra`
  variants; none under `sc` or `tso`.
- Step 2: `memory_models` `sc`, `tso` and `ra`.
- Step 3: `{EN-1}`; the empty set; `{test candidate}` for the `sc`
  request; for the candidate without `memory_models` registered alone,
  `{candidate}` for the `sc` request and the empty set for the `tso` and `ra`
  requests.
- Step 4: the exact pairs in the table, preserving alternatives before
  transition-only deduplication and retaining existing classification-stop
  behavior.
- Step 5: exactly the outer load/outer store pair, with no parent/child or
  sibling pair.
- Step 6: identical warning endpoints in terminal JSON without changing the
  verdict, proof basis, counterexample or obligation identity; the reader
  rejects all three malformed variants.
