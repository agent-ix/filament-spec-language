---
id: TC-1112
title: "Evaluator differential corpus and harness"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-402
    type: verifies
---
# TC-1112: Evaluator differential corpus and harness

## Description

Verify FR-402's canonical corpus loader, std/no_std execution, and comparison
of completed semantics and deterministic value/search-limit outcomes.

## Test Procedure

1. Build a canonical bundle with `fr402/count-3`, an expected completed
   integer result of `3`, and valid source/package identity. Load it and run
   the case through both implementations.
2. Mutate the bundle to include unknown members, malformed encodings, an
   invalid bound, a mismatched package identity, and noncanonical case order.
   Load each variant.
3. Run cases whose values exceed a named value limit and searches that reach
   state, transition, candidate or iteration bounds through both
   implementations with identical bounds.
4. Feed the comparator pairs that differ in completed value, value-limit
   setting/needed amount, or search-limit position. Also feed deadline and
   cancellation stops at different positions.
5. Generate the same seeded corpus twice and run a bundle containing an
   intentionally incorrect implementation result alongside additional valid
   cases.

## Expected Results

- Step 1: the bundle round-trips canonically and both completed results have
  value `3`.
- Step 2: every malformed record is rejected with its case id, member path
  or line position; no invalid record is silently skipped.
- Step 3: completed values and deterministic value/search-limit results
  agree, including setting, bound, needed amount/count and relevant source
  location or route position.
- Step 4: each deterministic mismatch reports the differing field and both
  implementations; deadline/cancellation position differences are excluded
  from parity.
- Step 5: generation is byte-reproducible for the same seed and count; the
  incorrect result is reported and all other admitted cases still run.
- Records compare completed semantic outcomes and deterministic value/search
  limit results; diagnostic steps and deadline/cancellation stops are outside
  backend parity.
