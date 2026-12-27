---
id: TC-1396
title: "qualify covers the corpus, the lifecycle matrix and parity"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-567
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-353
    type: verifies
---
# TC-1396: qualify covers the corpus, the lifecycle matrix and parity

## Description

Verify that the `qualify` verdict requires all three parts of the final
path.

Scope: FR-567-AC-1 to FR-567-AC-5, FR-567-AC-7, FR-567-AC-8
and FR-567-AC-13 to FR-567-AC-15, FR-567-AC-18 and FR-567-AC-19.
Also covers FR-353-AC-6's conditional host requirement.

## Test Procedure

The runs through `fsl_qualification::qualify::run` may set a replacement generated-unit
count.

1. Run `qualify` over FR-353-AC-1's passing fixture corpus with the matrix
   cases and a linked test backend that delegates to the interpreter.
2. Through `fsl_qualification::qualify::run` under `test-support`, repeat with the matrix case set replaced by one whose `check`/`refusal`
   case expects exit 21.
3. The same way, repeat step 1 with FR-295-AC-1's rounding backend supplied
   instead.
4. Repeat step 1 with no non-interpreter backend, and with a substituted
   parity reference that returns `Fault`.

5. Read step 1's report's FSL version; build a scratch copy whose
   `filament-spec-language` package version is `9.9.9` and run step 1 there.
6. Through `fsl_qualification::qualify::run`, repeat step 1 with a replacement
   generated-unit count of 3 and a backend counting its `prepare` calls; run
   `cargo xtask qualify` with `--count 3`; inspect the values the `parity`
   part takes with no replacement.
7. Repeat step 1 with an added `runtime`/`run` vector that expects a value and
   names an absent source file, then over a corpus with two vectors of one id
   and over one with a parent-traversing input path.
8. Through the selected official Driver host, run FR-350's three worked
   specialized native Runtime cases and inspect the public provider-aware
   operation's path, caller limits/overrides, cancellation and original
   source identities. Inspect the executing plan's providers and use the
   negotiated-method plan control to reach its real negotiation callback.
   Repeat with the required host absent through both the library and legacy
   entry, before any qualification part may run. Then use a valid legacy
   function-only corpus whose selected operation mappings require no host,
   with the optional host absent and all other preflight requirements met.
9. With a linked delegating backend, give parity one valid function-entry
   vector and one valid recognized vector of each specialized family. Keep
   matching corpus oracles and inspect the built cases and existing
   not-selected count, alongside the complete three-part verdict. Retain
   step 7's actual selected-function unbuildable control and the existing
   no-backend control.
10. Invoke hosted qualification with FR-563-AC-24's correct child, wrong
    child, both children in each order, and no supplied backend. Read the
    text and JSON reports. Repeat with a mismatched descriptor and with a
    backend that cancels the caller's handle during preparation.

Tag the tests `#[trace("TC-1396", "<AC id>")]`.

## Expected Results

- Step 1: `complete-v1: qualified`, three parts passed, exit 0.
- Step 2: `not-qualified` naming `lifecycle-matrix/check/refusal`, exit 1,
  with the `corpus` part passed.
- Step 3: `not-qualified` naming `parity/jit` and its finding, exit 1.
- Step 4: parity `no-backend` and `complete-v1: qualified`, exit 0; then
  `not-qualified` naming `parity/jit` with a `reference-fault` finding,
  exit 1.
- Step 5: the version equals the crate's `CARGO_PKG_VERSION`, then
  `9.9.9`.
- Step 6: a pass, with one `prepare` call per corpus parity case and three
  more; `--count` refused, exit 2; the defaults are FR-295's seed and count
  10,000 and `ParityLimits::default()`.
- Step 7: `not-qualified` naming `parity/jit` with an `unbuildable-case`
  finding for that vector, the other vectors executed, exit 1; then for each of
  the two corpora a preflight refusal with no `prepare` call and no verdict,
  exit 2.
- Step 8: the specialized values/public refusal documents retain their
  complete owned representation; no no-analysis sentinel, new registry or
  fabricated lifecycle result replaces the host. Without the required host,
  both entries emit the existing typed preflight refusal, exit 2, with no
  corpus, matrix or parity work. The otherwise valid legacy function-only
  run does not refuse merely because the optional host is absent.
- Step 9: parity builds the one function case, compares it and the generated
  units, and counts three corpus vectors not selected. Those recognized
  specialized fixture vectors have no executed comparison or parity PASS;
  a corpus match alone does not establish such parity. Existing function
  unbuildable findings, three-part failures and no-backend handling remain
  unchanged.
- Step 10 reports a passed `parity/aot` and exits 0 for the correct child.
  It reports a failed `parity/aot` and exits 1 when either descriptor order
  includes the wrong child. With no supplied AOT, the report lacks an AOT
  result. The bad descriptor refuses before any part runs. Caller
  cancellation returns its existing typed cause without a verdict.
