---
id: TC-1642
title: "SMT cross-check aggregation for bounded and inductive certificates"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-290
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-314
    type: references
---
# TC-1642: SMT cross-check aggregation for bounded and inductive certificates

## Description

Verify the temporal SMT backend's Z3 cross-check aggregation and FSL terminal
settlement for bounded and inductive certificates (FR-290-AC-16, AC-21). Use a
Rust test-double solver executable that returns a selected result for each
query invocation. Exercise the production Codegen entry point and FSL
settlement; do not derive expected verdicts from the implementation under
test.

## Test Procedure

1. Supply one bounded certificate query. Drive the cvc5 side through the
   accepted certified proof, the accepted proof without a certificate, a
   reproduced counterexample, and an inconclusive result. For each applicable
   cvc5 result, drive the test double to return Z3 `unsat`, `sat`, and
   `unknown`, and drive the no-cross-check path.
2. Supply an inductive certificate with base and step queries. Have the test
   double return `unsat` for both queries; `sat` for the base; `unknown` for
   the base followed by `sat` for the step; `unsat` for the base followed by
   `sat` for the step; and `unknown` for one query with `unsat` for the other.
   For `sat` on the base, assert that Codegen short-circuits and does not start
   a Z3 invocation for the step query.
3. For the inductive case, make Z3 time out or return an unsuccessful result
   on one query with no `sat` result on the other, and verify the aggregate is
   inconclusive. Make Z3 unavailable or unable to start on either query after
   a prior query returned `unsat`, and verify no partial verdict is supplied.
4. Serialize each accepted terminal record and read it back; inspect the
   typed `CrossCheckRun`, terminal value, certification, disagreement cause,
   and warning where applicable.

## Expected Results

- Step 1 follows every applicable row of FR-290-AC-16: certified cvc5 proof
  stays `proved`, `certified` with the Z3 verdict; an uncertified cvc5 proof
  with Z3 `Proved` stays `proved`, `uncertified`, and with Z3 `Refuted` is
  `inconclusive` with `CrossCheckDisagreement`; reproduced counterexamples
  and cvc5 inconclusive results settle with the specified disagreement or
  refutation behavior. With no cross-check, cvc5's settlement is retained
  with `cross-check-absent{z3}` and no `cross_check` member.
- Step 2 aggregates the two Z3 results: two `unsat` results give `Proved`; a
  `sat` result on either the base or step query gives `Refuted`. A base-query
  `sat` prevents the step invocation; an `unknown` base followed by `sat` on
  the step still gives `Refuted`; `unknown` with no `sat` gives
  `Inconclusive`.
- Step 3: timeout or another unsuccessful result with no `sat` gives
  `Inconclusive`. If Z3 is unavailable or cannot start on any query, its
  cross-check is absent; no result from an earlier query becomes a partial
  verdict.
- Step 4: every terminal record round-trips equal, and FSL's cvc5-derived
  certification remains authoritative.

