---
id: TC-875
title: "The conformance runner executes vectors through public entry points and compares typed results"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-350
    type: verifies
  - target: ix://agent-ix/filament-specification/FR-336
    type: verifies
---
# TC-875: The conformance runner executes vectors through public entry points and compares typed results

## Description

Verify FSL's corpus adapter, dispatch and typed-result settlement through the public entry points. FSpec FR-336 owns the corpus schema, input encodings and expected-result vocabulary; this test uses its contract through a test helper and does not maintain a second schema or vector definition.

Scope: FR-350-AC-1, FR-350-AC-2, FR-350-AC-8, FR-350-AC-9,
FR-350-AC-10 and FR-350-AC-37 to FR-350-AC-42.

## Test Procedure

1. Use the shared test helper and FSpec FR-336 contract to prepare FSL-applicable positive vectors for compile, run with object context, replay and format. Include call inputs that exercise scalar and object-context arguments, and a replay input whose byte provisions are available to the vector.
2. Include a refusal vector for an ill-typed unit operation, one copy whose expected refusal differs from FSL's actual refusal, and one expected refusal over source FSL admits.
3. Run the qualification entry point over this corpus and inspect each per-vector outcome and the public-operation invocation records.
4. Run a populated model with inherited reference collections and optional references constrained by `subsets`, then with the target field redefined. Both valid snapshots pass. Change either the subsetting collection or optional reference to an admitted object absent from the target field: native admission refuses `subsetting-violation`. The original snapshot member order is retained. At the exact admission work bound the valid case passes, one unit short stays incomplete; repeating the population for a second parameter consumes the same cumulative admission budget.

5. Supply a canonical, schema-valid corpus whose independently authored
   expected value contains 50,000 nested singleton arrays and differs from
   the operation's result. Exercise the complete preflight, typed decoding,
   comparison, report serialization and release path on a bounded test stack.
   It reports `failed` with that unchanged oracle, and a repeated run retains
   the same report bytes; it neither aborts nor silently truncates the oracle.

6. Through the selected production host, run the three worked specialized
   native Runtime cases in FR-350. List each complete source/model/initial
   closure, including the actual ConfigVersion model for `Release`. Compare
   each entire parsed public document with its independently authored oracle
   and retain the operation's actual document bytes. Inspect the plan's real
   provider assembly rather than replacing it with a clause-only sentinel.
   Retain the worked `Release` source's actual `depends [safe]` edge and use
   FR-753-AC-5's separate negotiated-method control to exercise the host's
   real negotiation callback; all-model-based steps do not invoke it.
7. Independently change an expected retained trace witness, provenance
   member, plan step disposition and synthesis candidate while leaving its
   outer status unchanged. Repeat each unchanged request to compare its
   returned bytes for determinism.
8. Run the genuine zero-case/zero-trace-length testing controls, string-seed
   or missing-name plan controls, and missing-declaration or zero-work
   synthesis controls. Inspect their complete public Execute refusal
   documents, including the owning diagnostic pointers.
9. Remove or unlist each program, model, initial, universe and supported
   extension reference; use absolute, parent-traversing and escaping paths;
   then supply duplicate requests, malformed JSON, mixed native selectors
   and a legacy call beside a specialized native request. Check the failing
   referring member and that no host operation ran. Retain the existing
   function/clause/analyze/replay/monitor controls as separate modes.
10. Give the shared parity caller a fixture with one valid function-entry
    vector and one valid recognized vector for each specialized family.
    Inspect its built function cases and existing not-selected count.
    Identify the three specialized vector ids in the fixture and confirm
    that none becomes a function case or an executed/pass comparison.
    Retain the existing selected defective-function controls separately.

Tag the tests `#[trace("TC-875", "FR-350-AC-1", "FR-350-AC-2", "FR-350-AC-8", "FR-350-AC-9", "FR-350-AC-10", "FSpec-FR-336-AC-4", "FSpec-FR-336-AC-7", "FSpec-FR-336-AC-8")]`.
Tag each specialized control with the FR-350-AC-37 to FR-350-AC-42 criteria
it actually asserts.

## Expected Results

- Step 1: each positive vector is `passed` by the corresponding public operation. The run operation receives the typed `Call` and the object context admitted for that vector; replay reaches FR-098 with its supplied bytes and settles under FR-072. No vector is routed through an internal operation that its caller cannot reach.
- Step 2: `passed`; `failed` holding expected `ill_typed`/`type-mismatch` and actual `ill_typed`/`unit-mismatch`; `failed` holding the expected refusal and the actual success.
- Step 4: no invalid subset is admitted by dropping field values; inherited and redefining storage supply both original field identities. The cumulative S3 admission budget remains shared across parameters, and each evaluation uses the caller's supplied bounds without an argument resetting or replenishing them.
- Step 5: the mismatching oracle is retained in the failed report, byte equal across repeated runs, without recursive stack failure.
- Step 6: the model-trace case retains its real four-inc minimal refutation
  and coverage; `Release` retains its executed plan dispositions/methods;
  `Pick` retains checked canonical candidate 7 and its complete outcome.
  Specialized success has no invented lifecycle envelope when its public
  outcome is absent, and no wrapper, nullable or conditional field is lost.
- Step 7: every mutation fails full comparison, with the complete unequal
  expected and actual values retained. Equal executions have equal public
  output bytes; oracle whitespace is not a separate comparison gate.
- Step 8: each product refusal matches its independent complete native
  envelope. Consumer exclusion, emit-only output, a scalar shrinker or a bare
  helper error does not satisfy a specialized product control.
- Step 9: each invalid closure/mode fails with the existing corpus-decode or
  input-I/O tool failure before execution, while unchanged modes keep their
  existing result contracts and authored identities/limits.
- Step 10: only the valid function vector becomes a corpus parity case, and
  the existing report counts three corpus vectors not selected. None of the
  three specialized fixture vectors becomes a function call, comparison,
  parity PASS or unbuildable finding. Existing selected defective-function
  findings are unchanged; no new report field or parity disposition is used.
