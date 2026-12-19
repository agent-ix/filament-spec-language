---
id: TC-1284
title: "FSL source reaches the division, zero-divisor and state-core rows"
type: TC
relationships:
  - target: ix://agent-ix/filament-specification/TC-192
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-495
    type: verifies
---
# TC-1284: FSL source reaches the division, zero-divisor and state-core rows

## Description

Verify that each FSpec scalar row named by FR-495 is reachable from FSL source
with the two observations the requirement states: the check refusal under
`CheckMode::Linked` and the kernel outcome under `CheckMode::Kernel`; and that a
state-core declaration is refused as a declaration before any of its
expressions is classified; and that an integer division over unbounded
`Integer` operands settles `requires-bound` against a finite backend without
narrowing. Scope: FR-495-AC-1 to FR-495-AC-4, FR-495-AC-6, FR-495-AC-7, FR-495-AC-8, FR-495-AC-9 and,
through FSpec TC-266, FR-495-AC-5.

## Test Procedure

1. Under `filament.value.complete/v1` and each of the three integer-division
   definitions, check the functions `s1` to `s9` of FR-495-AC-1 under
   `CheckMode::Linked`.
2. Check the bounded-result forms of FSpec TC-192 DIV-05, DIV-06, DIV-12,
   DIV-15 and DIV-16 under `CheckMode::Kernel`, evaluate each with the operands
   and finite value/storage bounds the row states, once per division
   definition, and compare the semantic outcome or typed stop, cause and
   `expected` domain with the row.
3. Check the divisions of FR-495-AC-3 under `CheckMode::Linked`, then check
   the same bodies under `CheckMode::Kernel` and evaluate them at a zero
   divisor under the finite limits of TC-185 D06 and D15, TC-192 DIV-01 and
   DIV-11 and TC-187 U27.
4. Under a header profile naming `filament.state.core/v1` alone, check the
   functions and the `invariant`, `pre` and `post` clauses of FR-495-AC-4; then
   check the same function bodies under `filament.value.complete/v1` and evaluate
   them.
   Also check `7 / 3 = rational(7, 3)` as a clause body under each profile, with and
   without a rational type expected (FR-495-AC-6), and the complete-facet
   function bodies `sl1` and `sl2` of FR-495-AC-9 (FSpec TC-192 DIV-18).
5. Run FSpec TC-192 DIV-14 through the registered SMT backend, once with a cvc5
   provider in the lock and once without.
6. Under each division definition, check `q` of FR-495-AC-7 and its `rem` and
   `mod` variants; read each operator's requirement record; write the request
   and settle each item in a locked run with a cvc5 provider registered beside
   a test descriptor advertising (`value-validity`, `bounded`) whose
   disposition is `requires-bound`, then in a locked run with that bounded
   descriptor alone and no SMT provider.

Tag the test `#[trace("FR-495-AC-1", "FR-495-AC-2", "FR-495-AC-3", "FR-495-AC-4", "FR-495-AC-6", "FR-495-AC-9", "TC-1284")]`; step 5 additionally carries `FR-495-AC-5`, `FSpec-FR-147-AC-7` and `FSpec-FR-147-AC-8` and depends on the provider; step 6 carries `FR-495-AC-7`, `FSpec-FR-147-AC-3` and `FSpec-FR-147-AC-8`.
Vectors are referenced by FSpec row ID, never copied.

## Expected Results

- Step 1: `s1` to `s5` check; `s6`, `s7` and `s8` refuse
  `undefined_expression`/`unproved-range` at the operator; `s9` refuses
  `undefined_expression`/`unproved-nonzero`.
- Step 2: every row gives the outcome its FSpec row states; the refused rows
  expose no quotient or remainder, and a reached bound names its setting,
  needed amount and location.
- Step 3: each division refuses `undefined_expression`/`unproved-nonzero` at
  the operator under `CheckMode::Linked` unless its divisor range excludes zero
  or an exact nonzero guard holds; under `CheckMode::Kernel` each zero divisor
  evaluates to `Undefined::DivisionByZero` (`division-by-zero`) or to the
  typed finite-bound stop of its row, with no value.
- Step 4: each function declaration refuses
  `unsupported_construct`/`declaration-form` once and none of its operators is
  refused as an expression; each clause body refuses
  `unsupported_construct`/`expression-form` at its operator; under complete
  value the function bodies check and evaluate. The `7 / 3` clause body
  refuses `ill_typed`/`type-mismatch` at the `/` under state core; under complete
  value it checks only with the rational type expected. `sl1` checks and gives `7/3`; `sl2` refuses `ill_typed`/`type-mismatch`.
- Step 5: with a provider, the holding obligation is `proved` and the violated one `refuted`
  with a replayable counterexample; without one the row is reported pending on the provider.
- Step 6: each record's extent is `Unbounded` over `a` and `b`; each item is
  written with `finite_bound_available` true and the bounded descriptor's item
  settles `requires-bound` with no harness and no evaluation in the run with
  cvc5 registered, and the same in the run without it; no operand is narrowed
  to an `Int[..]`.

### Public compile-facade admitted division law

Obtain Euclidean, Floor and Truncating selections through the actual native
`admit_integer_division` owner admission, retaining the admitted capability and
its definition references. Through the existing public `fsl-replay` compile
entry, pass each selection for genuine bounded-operand functions with an
`Integer` result and bodies `a div b` and `a rem b`. Use dividend bounds
`Int[-9,9]`, positive nonzero divisor bounds `Int[1,4]` and negative nonzero
controls `Int[-4,-1]`; choose concrete values from FSpec TC-192 that distinguish
the laws. Inspect the checked capability and original emitted operation-law
references, then run the existing source-backed FSL/CG agreement path with the
same source, operands and admitted law. Require the owner-defined
quotient/remainder and typed outcome semantics required by the
IR-1391 cells. CG may strict-read the original emitted checked-package bytes
through its existing intake. No new FSL byte-only execution entry is required,
and no assignment to a private declarations field is this public-facade test.

Omit the demanded selection and require typed
`MissingSelection(IntegerDivision)` at `div`/`rem`, with no compiled result.
Present unknown, multiple, foreign or incompatible definition bindings to the
source-backed owner admission and preserve its distinct typed refusal before
execution. Compile an ordinary non-division function and a `mod`-only function
without the optional selection; the latter uses its existing Euclidean core.
Keep nonzero/range checking and zero-divisor outcomes unchanged. Trace this
new public-path test with `#[trace("TC-1284", "FR-495-AC-8")]`; reference FSpec
vectors rather than copying their catalogs. This procedure supplies the
admitted law to CG/source-backed IR-1391 agreement. A new byte-only execution
surface, another execution API/owner chain, and CG result-bound inference are
outside this FSL selection scope; no whole integration-acceptance claim follows.
