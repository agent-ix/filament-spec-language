---
id: TC-1386
title: "The parity runner reports every difference and every nondeterministic result"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-563
    type: verifies
---
# TC-1386: The parity runner reports every difference and every nondeterministic result

## Description

Verify that `run_parity` passes a backend equal to the interpreter, fails a
backend that differs in any one compared member, fails a nondeterministic
backend, and reports findings up to its limit while reaching every unit.

Scope includes FR-563-AC-1, FR-563-AC-2, FR-563-AC-3, FR-563-AC-7,
FR-563-AC-9, FR-563-AC-24 and FR-563-AC-25.

## Test Procedure

1. Run `run_parity` with a test backend that delegates to the interpreter,
   over the corpus and the default generated units.
2. Run it once with each of eight test backends that alter exactly one
   compared member on one chosen entry: `Ok` to `Err`, outcome kind,
   completed value, typed cause, `Location`, loss records, `Incomplete`
   stop kind or bound, `CallFailure` payload. Run it with a backend that returns
   `Fault` on one entry.
3. Run it with a backend whose result alternates on repeated calls for one
   entry.
4. Run it with a backend that alters 150 entries, at the default
   `max_reported`, counting the units the runner reaches.
5. Run it over the FR-563-AC-9 corpus fixture with a backend that returns 6
   for `inc(4)`.
6. Run FR-563-AC-24 with the Rust child backend in correct and wrong modes.
   Count the child's successful exchanges for each argument.
7. Supply a descriptor whose AOT label disagrees with its JIT backend and
   a matching interpreter descriptor in separate runs. Supply both child
   fixtures under their matching AOT kind in a third run.

Tag the tests `#[trace("TC-1386", "<AC id>")]`.

## Expected Results

- Step 1: no finding, a compared count above zero, exit code 0.
- Step 2: each run has exactly one `difference` naming the altered member and
  carrying the seed, unit index, source bytes, entry, arguments and both
  results; the `Fault` run has one `difference`.
- Step 3: one `nondeterministic` finding naming the entry and arguments.
- Step 4: 100 findings held, total 150, and every unit reached.
- Step 5: one parity case, id the `run` vector's, tuple `(4)`; two vectors
  counted not selected; one `difference` carrying the vector id and `(4)`.
- Step 6 records two child exchanges per input and two comparisons in both
  modes. The correct child passes. The wrong child gives one completed-value
  `difference` with both results and the reproducing case, and exits 1.
- Step 7 refuses each invalid descriptor at exit 2 before preparation, and
  retains separate AOT reports in caller order for both children.
